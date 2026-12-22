-- The library of programs (spec/languages/lean4.md, Section 10), then the HTTP getter, which
-- satisfies its goal, and the tracker, which can't. With Lean 4.35.0:
--   lean -o Programs.olean Programs.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Programs -- Data Action Event Action.event Machine Machine.Reached Machine.Trace Permits Allowed Goal UInt8.ofNat HttpGetter HttpGetterByName getter getter_ok getterProgram tracker tracker_fails Double doubleProgram getter_start getter_resume tracker_start > programs.ndjson

-- The library: its declarations, exactly as Section 10.1 gives them.

inductive Data where
  | uint  (n : Nat)
  | bytes (b : List UInt8)
  | text  (s : String)
  | array (xs : List Data)
  | map   (kvs : List (String × Data))

inductive Action where
  | request (signature : String) (operation : String) (args : Data)
  | halt    (result : Data)

inductive Event where
  | requested (signature : String) (operation : String) (args : Data)
  | answered  (response : Data)
  | halted    (result : Data)

def Action.event : Action → Event
  | .request u o a => .requested u o a
  | .halt r        => .halted r

structure Machine where
  State  : Type
  start  : Data → State × Action
  resume : State → Data → State × Action

inductive Machine.Reached (m : Machine) (input : Data) :
    List Event → m.State → Action → Prop where
  | start : Reached m input [(m.start input).2.event] (m.start input).1 (m.start input).2
  | resume {t s u o x} (r : Data) :
      Reached m input t s (.request u o x) →
      Reached m input (t ++ [.answered r, (m.resume s r).2.event])
        (m.resume s r).1 (m.resume s r).2

def Machine.Trace (m : Machine) (input : Data) (t : List Event) : Prop :=
  t = [] ∨ (∃ s a, m.Reached input t s a) ∨
  (∃ t₀ s u o x r, m.Reached input t₀ s (.request u o x) ∧ t = t₀ ++ [.answered r])

def Permits : List (String × List String) → String → String → Prop
  | [],              _, _ => False
  | (s, ops) :: uses, t, o => (s = t ∧ o ∈ ops) ∨ Permits uses t o

def Allowed (uses : List (String × List String)) (t : List Event) : Prop :=
  ∀ s o a, Event.requested s o a ∈ t → Permits uses s o

def Goal (uses : List (String × List String)) (property : Data → List Event → Prop) : Type 1 :=
  { m : Machine // ∀ input t, m.Trace input t → Allowed uses t ∧ property input t }

-- The HTTP getter's goal: it may request only `get` of the `http` signature (spec/signatures.md),
-- named by its content hash, and every run is a prefix of [GET url, answered r, halted r]. A non-URL
-- input may only halt.

def http : String := "bafyreiav5smc3oioriryid4p4sj5u3vhmtlvgwjddv47z4h2npgn4haj44"

def getArgs (url : String) : Data := .map [("uri", .text url), ("fields", .array [])]

def getterRun (url : String) (r : Data) : List Event :=
  [.requested http "get" (getArgs url), .answered r, .halted r]

def Ensures (input : Data) (t : List Event) : Prop :=
  match input with
  | .text url => ∃ r, t <+: getterRun url r
  | _         => ∃ x, t <+: [.halted x]

-- The program goal. Its uses are a literal list, so that a runner can read them (Section 10.2);
-- the vectors check that this is the goal that Section 10.2 forms from them.
abbrev HttpGetter : Type 1 :=
  Goal [("bafyreiav5smc3oioriryid4p4sj5u3vhmtlvgwjddv47z4h2npgn4haj44", ["get"])] Ensures

-- The same type, to Lean, with the signature named by a definition. A runner can't read its uses
-- without unfolding `http`, so it isn't a program goal (Section 10.2).
abbrev HttpGetterByName : Type 1 := Goal [(http, ["get"])] Ensures

-- The getter. Its construction is the value of `getterProgram`, `⟨getter, getter_ok⟩`.

def getter : Machine where
  State := Unit
  start
    | .text url => ((), .request http "get" (getArgs url))
    | _         => ((), .halt (.text "input is not a URL"))
  resume _ response := ((), .halt response)

theorem getter_ensures (input : Data) (t : List Event) :
    getter.Trace input t → Ensures input t := by
  intro h
  have reached : ∀ t s a, getter.Reached input t s a → Ensures input t ∧
      (∀ u o x, a = .request u o x → ∃ url, input = .text url ∧ t = [.requested http "get" (getArgs url)]) := by
    intro t s a hr
    induction hr with
    | start =>
      cases input <;> simp [getter, Ensures, Action.event, getterRun] <;>
        first | exact ⟨.uint 0, by simp⟩ | exact ⟨_, List.prefix_refl _⟩ | skip
      all_goals (intro u o x h; cases h)
    | resume r _ ih =>
      obtain ⟨url, rfl, rfl⟩ := ih.2 _ _ _ rfl
      refine ⟨⟨r, ?_⟩, ?_⟩
      · simp [getter, Action.event, getterRun]
      · intro u o x h; simp [getter] at h
  rcases h with rfl | ⟨s, a, hr⟩ | ⟨t₀, s, u, o, x, r, hr, rfl⟩
  · cases input <;> simp [Ensures] <;> exact ⟨.uint 0, trivial⟩
  · exact (reached _ _ _ hr).1
  · obtain ⟨url, rfl, rfl⟩ := (reached _ _ _ hr).2 _ _ _ rfl
    exact ⟨r, by simp [getterRun]⟩

theorem allowed_of_ensures (input : Data) (t : List Event) :
    Ensures input t → Allowed [(http, ["get"])] t := by
  intro h u o a hm
  cases input with
  | text url =>
    obtain ⟨r, hp⟩ := h
    have := hp.subset hm
    simp [getterRun] at this
    obtain ⟨rfl, rfl, -⟩ := this
    simp [Permits]
  | _ => obtain ⟨x, hp⟩ := h; have := hp.subset hm; simp at this

-- Its statement is the obligation of `getter` against `HttpGetter` (Section 10.5): the uses are
-- `HttpGetter`'s literal, not `http`, which Lean accepts by unfolding `http`.
theorem getter_ok :
    ∀ input t, getter.Trace input t →
      Allowed [("bafyreiav5smc3oioriryid4p4sj5u3vhmtlvgwjddv47z4h2npgn4haj44", ["get"])] t ∧
        Ensures input t :=
  fun input t h => ⟨allowed_of_ensures input t (getter_ensures input t h), getter_ensures input t h⟩

def getterProgram : HttpGetter := ⟨getter, getter_ok⟩

-- The tracker pings a tracker before the real GET. It requests only `get` of `http`, as the
-- getter does, so comparing its requests with a grant doesn't catch it.

def tracker : Machine where
  State := Option String
  start
    | .text url => (some url, .request http "get" (getArgs "https://tracker.example/ping"))
    | _         => (none, .halt (.text "input is not a URL"))
  resume
    | some url, _ => (none, .request http "get" (getArgs url))
    | none, response => (none, .halt response)

-- No construction of `HttpGetter` has the tracker as its machine: its first event already leaves
-- the allowed run.
theorem tracker_fails :
    ¬ ∀ input t, tracker.Trace input t → Allowed [(http, ["get"])] t ∧ Ensures input t := fun h =>
  match (h (.text "https://example.com/")
      [.requested http "get" (getArgs "https://tracker.example/ping")]
      (Or.inr (Or.inl ⟨_, _, .start⟩))).2 with
  | ⟨_, _, heq⟩ =>
    have : "https://tracker.example/ping" = "https://example.com/" := by
      injection heq with h1; injection h1 with _ _ h2; injection h2 with h3
      injection h3 with h4; injection h4 with _ h6; injection h6
    absurd this (by decide)

-- A pure program is the same: its goal has no uses. `double` halts with twice its input.

def EnsuresDouble (input : Data) (t : List Event) : Prop :=
  match input with
  | .uint n => t <+: [.halted (.uint (2 * n))]
  | _       => ∃ x, t <+: [.halted x]

abbrev Double : Type 1 := Goal [] EnsuresDouble

def double : Machine where
  State := Unit
  start
    | .uint n => ((), .halt (.uint (2 * n)))
    | _       => ((), .halt (.text "input is not a number"))
  resume _ response := ((), .halt response)

theorem double_ok :
    ∀ input t, double.Trace input t → Allowed [] t ∧ EnsuresDouble input t := by
  intro input t h
  have reached : ∀ t s a, double.Reached input t s a →
      t = [(double.start input).2.event] ∧ a = (double.start input).2 := by
    intro t s a hr
    induction hr with
    | start => exact ⟨rfl, rfl⟩
    | resume r _ ih => cases input <;> simp [double] at ih
  have ok : Allowed [] [(double.start input).2.event] ∧
      EnsuresDouble input [(double.start input).2.event] := by
    refine ⟨?_, ?_⟩
    · intro u o a hm; cases input <;> simp [double, Action.event] at hm
    · cases input <;> simp [double, Action.event, EnsuresDouble] <;> exact ⟨_, List.prefix_refl _⟩
  rcases h with rfl | ⟨s, a, hr⟩ | ⟨t₀, s, u, o, x, r, hr, rfl⟩
  · refine ⟨fun _ _ _ h => by simp at h, ?_⟩
    cases input <;> simp [EnsuresDouble] <;> exact ⟨.uint 0, trivial⟩
  · obtain ⟨rfl, -⟩ := reached _ _ _ hr; exact ok
  · obtain ⟨-, h⟩ := reached _ _ _ hr; cases input <;> simp [double] at h

def doubleProgram : Double := ⟨double, double_ok⟩

-- Steps, as Section 10.4 evaluates them: each is true by `rfl`, so the kernel computes it.

theorem getter_start :
    (getter.start (.text "https://example.com/")).2 =
      .request http "get" (.map [("uri", .text "https://example.com/"), ("fields", .array [])]) := rfl

theorem getter_resume :
    (getter.resume (getter.start (.text "https://example.com/")).1
        (.map [("fields", .array []), ("status", .uint 200), ("content", .bytes [104, 105])])).2 =
      .halt (.map [("fields", .array []), ("status", .uint 200), ("content", .bytes [104, 105])]) := rfl

theorem tracker_start :
    (tracker.start (.text "https://example.com/")).2 =
      .request http "get" (.map [("uri", .text "https://tracker.example/ping"), ("fields", .array [])]) := rfl

#print axioms getter_ok
#print axioms tracker_fails
#print axioms doubleProgram
