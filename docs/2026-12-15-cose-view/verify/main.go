// Verifies a Cronch object's COSE view with go-cose, as an outsider would: the public keys come
// from the payload's "by", and every signature must verify.
package main

import (
	"crypto/ed25519"
	"errors"
	"fmt"
	"os"

	"github.com/cloudflare/circl/sign/mldsa/mldsa65"
	"github.com/fxamacker/cbor/v2"
	"github.com/veraison/go-cose"
)

type edV struct{ k ed25519.PublicKey }

func (v edV) Algorithm() cose.Algorithm { return cose.Algorithm(-19) }
func (v edV) Verify(m, s []byte) error {
	if ed25519.Verify(v.k, m, s) {
		return nil
	}
	return errors.New("Ed25519: bad signature")
}

type mlV struct{ k *mldsa65.PublicKey }

func (v mlV) Algorithm() cose.Algorithm { return cose.Algorithm(-49) }
func (v mlV) Verify(m, s []byte) error {
	if mldsa65.Verify(v.k, m, nil, s) {
		return nil
	}
	return errors.New("ML-DSA-65: bad signature")
}

func main() {
	raw, _ := os.ReadFile(os.Args[1])
	var msg cose.SignMessage
	if err := msg.UnmarshalCBOR(raw); err != nil {
		panic(err)
	}
	var obj struct {
		By map[string][]byte `cbor:"by"`
	}
	if err := cbor.Unmarshal(msg.Payload, &obj); err != nil {
		panic(err)
	}
	var vs []cose.Verifier
	for _, s := range msg.Signatures {
		alg, _ := s.Headers.Protected.Algorithm()
		switch alg {
		case -19:
			vs = append(vs, edV{obj.By["Ed25519"]})
		case -49:
			var k mldsa65.PublicKey
			if err := k.UnmarshalBinary(obj.By["ML-DSA-65"]); err != nil {
				panic(err)
			}
			vs = append(vs, mlV{&k})
		}
	}
	fmt.Printf("%d signature(s): ", len(vs))
	if len(vs) != len(obj.By) {
		fmt.Println("REJECTED: a key in \"by\" has no signature")
		os.Exit(1)
	}
	if err := msg.Verify(nil, vs...); err != nil {
		fmt.Println("REJECTED:", err)
		os.Exit(1)
	}
	fmt.Println("all verify")
}
