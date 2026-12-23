import Canon.RingTheory.NilHecke.Schubert.Steps
import Canon.RingTheory.NilHecke.Schubert.Length
import Canon.RingTheory.NilHecke.Schubert.Word
import Canon.RingTheory.NilHecke.Schubert.Top

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- `HMul` from the leaves. -/
theorem Leaves.mul {R n} [CommRing R] [IsDomain R] (h : Leaves R n) : HMul R n :=
  stepMul R n (hWordSpec n) (h.stepWord (hWordSpec n) h.genMul h.desc2 h.desc3)

/-- `HTrans` from the leaves. -/
theorem Leaves.trans {R n} [CommRing R] [IsDomain R] (h : Leaves R n) : HTrans R n :=
  stepTrans R n h.longest h.mul

/-- Independence (with `Leaves.sp`, the ungraded clause after Prop. 3.4) from the leaves. -/
theorem Leaves.li {R n} [CommRing R] [IsDomain R] (h : Leaves R n) : HLI R n :=
  stepLI R n h.trans h.top (hLin R n) (hLenZero n)

/-- Spanning (with `Leaves.li`, the ungraded clause after Prop. 3.4) from the leaves. -/
theorem Leaves.sp {R n} [CommRing R] [IsDomain R] (h : Leaves R n) : HSp R n :=
  stepSp R n h.trans h.top (hLin R n) (hKer R n) h.mul (hGen R n) (hOne R n) h.genMul h.longest
    (hLenZero n)

/-- Every leaf, for every `n`: layer A (`hGenMul`, `hLongest`, `hDesc2`, `hDesc3`), `HTop`
(`hTop_of_fields`) and the word property (`stepWord`). -/
theorem leaves : Leaves R n :=
  ⟨hGenMul n, hLongest n, hDesc2 n, hDesc3 n,
    hTop_of_fields R n (hGenMul n) (hLongest n) (hDesc2 n) (hDesc3 n) (stepWord R n),
    stepWord R n⟩

end MvPolynomial.Schubert
