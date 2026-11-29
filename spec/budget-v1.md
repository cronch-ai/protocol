# Cronch Federation Protocol: Budgets (`budget/v1`)

**Version:** 1\
**Status:** Draft

## Abstract

This document specifies `budget/v1`, an extension to the core of the Cronch federation protocol
by which a requester states the most it is willing to have consumed in answering a call: a limit
in each of one or more units, such as calls, money in a currency or a digital token, or the model
tokens that other extensions define. A budget is advisory: it informs the responder's work, but
does not bind it.

## Status of This Document

This document is a draft and is subject to change. Implementations based on it should expect
incompatible revisions before version 1 of the core is finalized.

## 1. Introduction

### 1.1. Scope

A call may cause its responder to consume resources: to run a model, to send calls of its own, or
to incur a charge. The core places no bound on them ([CORE], Section 11), and `deadline/v1` bounds
only time. This extension allows a requester to inform a responder of the amount of each resource
beyond which it does not want work done on its behalf, so that the responder may plan its work,
cease work that would exceed the budget, and pass a share of the budget to the calls it delegates.

The pricing of work, the settlement of charges between nodes, and the enforcement of a limit are
outside the scope of this document. Another extension may define them. This document defines units
of money in each currency (Section 3.2), so that nodes that price work alike can state limits in
it, and another extension may define units of its own, which may appear in a budget.

`budget-v1.cddl`, which accompanies this document, defines the structure of the extension's data
and of the detail of its failure reason in CDDL [RFC8610]. It is normative, together with the
requirements in this document that CDDL cannot express.

### 1.2. Conventions

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown
here.

Sections and paragraphs marked "Note" are informative.

### 1.3. Terminology

This document uses the terms defined in [CORE], Section 1.3, and the following:

Unit
: A resource that a budget limits, and the quantum in which it is counted, named by an extension
  name (Section 3).

Limit
: The greatest amount of a unit that a requester is willing to have consumed in answering a call.

Budget
: The limits that a call's `budget/v1` data states.

Required unit
: A unit whose name is one of the call's requirements ([CORE], Section 5.2), and which a responder
  must therefore count in order to act on the call (Section 5).

Consumption
: The amount of a unit that the responder, and the nodes to which it delegates, consume in
  answering a call (Section 3).

## 2. Extension Data

```cddl
budget = {
  "limits": amounts,
}

amounts = { + unit => amount }
amount = uint
unit = extension-name
```

The data of the extension is the byte string under the key `budget/v1` in an envelope's `ext`
([CORE], Section 5.2). It MUST be a single data item encoded in the profile of [CORE],
Section 2, and MUST match the rule `budget` of `budget-v1.cddl`, whose rule `extension-name` is that
of [CORE].

`limits`
: A map from each unit that the budget limits to its limit, as a count of the unit's quantum. It
  MUST contain at least one unit. Since it is a map in the profile, it contains each unit at most
  once. A limit MAY be zero.

The map is closed, as are the maps of the core ([CORE], Section 2.3): the data MUST NOT contain
any key other than `limits`.

A receiver that implements this extension MUST discard, without responding, a message whose
`budget/v1` data violates the encoding profile or does not match `budget-v1.cddl`. It MUST NOT
attempt to repair the data, nor treat the message as if it carried no budget.

Note: An amount is an unsigned integer, since the encoding profile has no fractional or negative
numbers. A unit whose resource is divisible, such as money, fixes a quantum small enough for the
amounts it counts.

## 3. Units

A unit is named by an extension name ([CORE], Section 6.5) in the namespace of the extension
that defines it, together with its quantum and the manner in which it is consumed.

A unit's name may be a requirement of a call ([CORE], Section 5.2). A receiver understands it if
it counts the unit (Section 5). A sender MUST NOT require a unit that the call's budget does not
limit.

The consumption of a unit includes what is consumed by every node to which the responder delegates
part of the call, as far as the responder knows it. A responder that cannot count a unit exactly
SHOULD count it in a way that does not underestimate it.

Note: Units for other resources, such as model tokens, are left to the extensions that define
them, which can fix the quantum and the manner of counting that each resource requires.

### 3.1. Calls

`budget/v1:calls`
: The number of calls sent in order to answer the call: those that the responder sends, and those
  that are sent in turn in order to answer them.

### 3.2. Money

A unit of money names a currency, by the standard that assigns it a code, and a power of ten:

`budget/v1:iso4217_<code>_e<k>`
: Money in the currency whose alphabetic code in ISO 4217 [ISO4217] [ISO4217-LIST] is `<code>`,
  such as a national currency.

`budget/v1:dti_<code>_e<k>`
: Money in the digital token whose Digital Token Identifier in ISO 24165 [ISO24165] [DTIF] is
  `<code>`, such as a cryptocurrency.

`<code>` is written in lowercase, and `<k>` is a decimal integer with no leading zero. Such a unit
counts in quanta of 10^-k of one unit of the currency: of its major unit, for a currency of
ISO 4217. For example:

- `budget/v1:iso4217_usd_e6` counts millionths of a US dollar, so a limit of one US dollar is
  `1000000`;
- `budget/v1:iso4217_eur_e2` counts euro cents; and
- `budget/v1:iso4217_usd_e0` counts whole US dollars.

The units of one currency, whatever their `<k>`, are the same resource counted in different quanta.
A budget MAY limit a currency in more than one of them, and each limit applies. A responder that
counts a currency counts it in every quantum.

The consumption of a unit of money is the cost of the work done in answering the call, in that
currency: what the responder accounts as its own cost, together with what it pays to others, such
as the nodes to which it delegates and the services it uses. A responder converts a cost incurred
in another currency at a rate of its choosing, and rounds a cost that is not a whole number of
quanta up. A budget that limits more than one currency limits that cost in each.

A unit of either form whose `<code>` its standard does not assign, for example a code that has been
withdrawn, is not one that this document defines. A responder does not count it, and so does not understand it as a requirement (Section 5).

Note: The sender chooses the quantum, so that a limit can be as fine as the work requires, since
the encoding profile has no fractional numbers. A currency's minor unit in ISO 4217, such as the
US cent, is too coarse for the cost of a single model call, for which `e6` or finer suits.

Note: The code is in lowercase because the name of an extension name is ([CORE], Section 6.5).
The two forms differ in their prefix, so that a code of one standard is never read as one of the
other.

## 4. Applicability

This extension applies only to calls, including the calls that extensions define ([CORE],
Section 6.5). A sender MUST NOT include `budget/v1` in an envelope whose payload is a response or
an unsolicited object. A receiver that implements this extension MUST ignore `budget/v1` in such
an envelope, after checking its data as Section 2 requires.

## 5. Processing by the Responder

A responder that implements this extension:

- SHOULD NOT begin work on the call if it does not expect to produce a useful result within the
  budget;
- SHOULD NOT allow the consumption of any unit to exceed its limit;
- SHOULD cease work on the call when continuing would exceed a limit; and
- SHOULD then respond promptly with the best result it has: a construction, complete or partial,
  if it has one, and otherwise a failure with the reason `budget/v1:exhausted` (Section 7).

A responder counts a unit if it implements the extension that defines the unit and can count its
consumption in answering the call. A responder that does not count a required unit does not
understand that requirement, so it responds with the reason `unsupported`, whose detail lists the
unit, and does not otherwise act on the call ([CORE], Section 5.2). The requester thus learns at
once that its limit in that unit would be disregarded. A responder MAY disregard a limit in a
unit that it does not count and that is not required.

A responder MAY refuse a call, with the reason `refused`, whose budget it judges too small.

A budget is advisory whether or not `budget/v1` is required in the call, and whether or not it
has required units. Requiring `budget/v1` has only the meaning that [CORE], Section 5.2, gives
it: a responder that does not implement this extension responds with the reason `unsupported`,
and does not otherwise act on the call. A required unit is one that the responder counts, not one
whose limit it observes.

Note: The budget is advisory because a requester cannot control, or verify, the resources that an
arbitrary node consumes. A requester that requires `budget/v1` learns at once that a responder
will disregard the budget.

### 5.1. Delegation

A responder that sends calls of its own in order to answer a call with a budget SHOULD include
`budget/v1` in each such call. The limits of the calls that it delegates, together with its own
consumption, SHOULD NOT exceed the limits of the call it answers. In particular, each call that it
sends counts one towards its own `budget/v1:calls`, so the `budget/v1:calls` limit of a delegated
call is at most the remaining `budget/v1:calls`, less one.

A unit that is required in the call it answers SHOULD be required in each delegated call that
limits it. A responder MAY add to a delegated call a limit in a unit that the call it answers does
not limit, for example to bound what it consumes on its own account.

## 6. Processing by the Requester

A requester MUST NOT rely on a responder's observance of a budget, which it cannot verify. It MAY
treat the `spent` of an `exhausted` detail (Section 7) as a report by the responder, and MUST NOT
treat it as a charge that this extension establishes.

## 7. Failure Reasons

This extension defines one failure reason ([CORE], Section 5.3). A failure with this reason MUST
carry a `detail`, which MUST be a single data item encoded in the profile of [CORE], Section 2,
and MUST match the rule that the reason names.

`budget/v1:exhausted`
: The responder ceased work because continuing would exceed a limit, and has no construction to
  offer. Its `detail` matches the rule `exhausted`.

```cddl
exhausted = {
  "unit": unit,
  ? "spent": amounts,
}
```

`unit`
: A unit whose limit continuing would have exceeded. It SHOULD be a unit of the call's budget.

`spent`
: Optional. The responder's account of its consumption of the units of the call's budget.

A receiver that implements this extension MUST discard, without responding, a response whose
failure has this reason and whose `detail` is absent, violates the encoding profile, or does not
match the rule the reason names.

A receiver that does not implement this extension treats this reason as `unsolved` ([CORE],
Section 5.3).

## 8. Security Considerations

**Unverifiable observance.** A requester cannot determine what a responder consumed, nor whether
it ceased work at a limit. This is why a budget is advisory (Section 5), and why `spent` is a
report rather than a measurement.

**Resource exhaustion.** A budget bounds what a requester asks to be consumed, not what a
responder is willing to consume. A responder may refuse any call, including one whose budget
exceeds what it is willing to serve. `deadline/v1` bounds time, independently of any budget.

**Alteration.** Unless the call is signed (`signed/v1`), any party that observes a call may alter
or remove its budget, for example to raise a limit in a unit of money. A responder that charges in
proportion to a budget SHOULD require that the call be signed.

**Disclosure.** A budget may reveal information about the requester's own budget, for example
that of the call it is itself answering, and about the price it is willing to pay.

## 9. References

### 9.1. Normative References

[CORE]
: "Cronch Federation Protocol: Core", version 1, `spec/core.md`.

[ISO4217]
: International Organization for Standardization, "Codes for the representation of currencies",
  ISO 4217:2015, <https://www.iso.org/iso-4217-currency-codes.html>.

[ISO24165]
: International Organization for Standardization, "Digital token identifier (DTI) — Registration,
  assignment and structure — Part 1: Method for registration and assignment", ISO 24165-1,
  <https://www.iso.org/standard/85546.html>.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14, RFC 2119, March
  1997, <https://www.rfc-editor.org/info/rfc2119>.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14, RFC 8174, May
  2017, <https://www.rfc-editor.org/info/rfc8174>.

[RFC8610]
: Birkholz, H., Vigano, C., and C. Bormann, "Concise Data Definition Language (CDDL)", RFC 8610,
  June 2019, <https://www.rfc-editor.org/info/rfc8610>.

### 9.2. Informative References

[ISO4217-LIST]
: "ISO 4217", Wikipedia, <https://en.wikipedia.org/wiki/ISO_4217>. The current and withdrawn
  codes, with their minor units.

[DTIF]
: Digital Token Identifier Foundation, the registration authority for ISO 24165, which publishes
  the registry of Digital Token Identifiers, <https://dtif.org/>.
