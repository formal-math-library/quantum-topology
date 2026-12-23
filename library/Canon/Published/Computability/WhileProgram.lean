/-
WHILE programs and their natural semantics with running times.
-/
import Mathlib.Data.Nat.Notation

/-!
# WHILE programs

A WHILE program is built from elementary instructions by sequencing, conditionals and loops; unlike
the program of a machine it has no jumps.  Its meaning is determined by that of the elementary
instructions and of the tests, which are partial functions on a set of states.

* `Published.Computability.WhileProgram I T`: the WHILE programs with elementary instructions in `I`
  and tests in `T`.
* `Published.Computability.WhileProgram.Run exec test p s t s'`: the program `p`, started in the
  state `s`, ends in the state `s'` after `t` units of time.
-/

namespace Published.Computability

/-- The syntax of *WHILE programs*: a program is either empty, or an elementary instruction, or one
of the compound programs `p; q`, `if b then p else q` and `while b do p`, where `p` and `q` are
programs and `b` is a test.

Original citation: Kfoury, Moll, Arbib, A Programming Approach to Computability.
See more: standard notion (Nipkow, Klein, Isabelle/HOL-IMP, theory Com, datatype com)
Convention: the sets `I` of elementary instructions, such as the assignments `x := y + z` to registers, and `T` of tests, such as the comparisons `x < y`, are parameters. -/
inductive WhileProgram (I T : Type*)
  /-- The empty program. -/
  | skip
  /-- An elementary instruction. -/
  | instr (i : I)
  /-- The program `p; q`: first `p`, then `q`. -/
  | seq (p q : WhileProgram I T)
  /-- The program `if b then p else q`. -/
  | ite (b : T) (p q : WhileProgram I T)
  /-- The program `while b do p`. -/
  | loop (b : T) (p : WhileProgram I T)

/-- The *natural semantics* (big-step operational semantics) of WHILE programs with running times:
the program `p`, started in the state `s`, ends in the state `s'`, and on the way it executes `t`
elementary instructions and tests.  The elementary instruction `i` changes the state `s` into
`exec i s`, and `test b s` is the truth value of the test `b` in the state `s`; where one of them
is undefined, the program breaks off without a result.

Original citation: Winskel, The Formal Semantics of Programming Languages.
See more: standard notion (Haslbeck, Nipkow, Hoare Logics for Time Bounds (Archive of Formal Proofs), theory
Big_StepT, inductive big_step_t)
Convention: an elementary instruction and a test take one unit of time each. -/
inductive WhileProgram.Run {I T S : Type*} (exec : I → S → Option S) (test : T → S → Option Bool) :
    WhileProgram I T → S → ℕ → S → Prop
  /-- The empty program takes no time. -/
  | skip (s : S) : Run exec test .skip s 0 s
  /-- An elementary instruction takes one unit of time. -/
  | instr {i : I} {s s' : S} (h : exec i s = some s') : Run exec test (.instr i) s 1 s'
  /-- The program `p; q` runs `q` from the state in which `p` ends. -/
  | seq {p q : WhileProgram I T} {s s' s'' : S} {t t' : ℕ} (hp : Run exec test p s t s')
      (hq : Run exec test q s' t' s'') : Run exec test (.seq p q) s (t + t') s''
  /-- If the test succeeds, a conditional runs its first branch. -/
  | iteTrue {b : T} {p q : WhileProgram I T} {s s' : S} {t : ℕ} (hb : test b s = some true)
      (hp : Run exec test p s t s') : Run exec test (.ite b p q) s (1 + t) s'
  /-- If the test fails, a conditional runs its second branch. -/
  | iteFalse {b : T} {p q : WhileProgram I T} {s s' : S} {t : ℕ} (hb : test b s = some false)
      (hq : Run exec test q s t s') : Run exec test (.ite b p q) s (1 + t) s'
  /-- If the test fails, a loop ends. -/
  | loopFalse {b : T} {p : WhileProgram I T} {s : S} (hb : test b s = some false) :
      Run exec test (.loop b p) s 1 s
  /-- If the test succeeds, a loop runs its body and starts again. -/
  | loopTrue {b : T} {p : WhileProgram I T} {s s' s'' : S} {t t' : ℕ} (hb : test b s = some true)
      (hp : Run exec test p s t s') (hl : Run exec test (.loop b p) s' t' s'') :
      Run exec test (.loop b p) s (1 + t + t') s''

end Published.Computability
