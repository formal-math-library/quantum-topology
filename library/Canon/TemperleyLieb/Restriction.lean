/-
The standard inclusion of the Temperley–Lieb algebra on `n` strands into the algebra on `n + 1`
strands, and the restriction of modules along it.
-/
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.TLBasic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

namespace TemperleyLiebB

namespace TL

universe v u

variable (k : Type u) [CommRing k] (δ : k)

/-- The standard inclusion of the Temperley–Lieb algebra on `n` strands into the algebra on
`n + 1` strands: the homomorphism of unital algebras that sends every generator to the generator
with the same index. On diagrams it adds one vertical strand after the last one.

See more: ridout-saint-aubin-temperley-lieb p.17
Convention: `inclusion k δ n` goes from `n` to `n + 1` strands: it is the source's `ι : TL_{n-1} → TL_n` with `n + 1` for its `n`, also for `n = 0`. The algebras are the diagram algebras `TL`, which the source identifies with the presented ones; `ℂ` and `β` are any commutative ring `k` and `δ`. -/
noncomputable def inclusion (n : ℕ) : TL k δ n →ₐ[k] TL k δ (n + 1) :=
  AlgHom.ofLinearMap (addStrand k δ n) addStrand_one addStrand_mul

/-- The restriction `V↓` of a module `V` over the Temperley–Lieb algebra on `n + 1` strands to
the algebra on `n` strands: the same additive group, on which an element `a` acts as its image
under the standard inclusion acts on `V`.

See more: ridout-saint-aubin-temperley-lieb p.17
Convention: `restrict k δ n V` is a module over the algebra on `n` strands for a module `V` over the algebra on `n + 1` strands: the source's `V↓` with `n + 1` for its `n`; `V` is any module, the source's standard modules `V_{n,p}` among them; `ℂ` and `β` are any commutative ring `k` and `δ`. -/
noncomputable def restrict (n : ℕ) (V : ModuleCat.{v} (TL k δ (n + 1))) :
    ModuleCat.{v} (TL k δ n) :=
  (ModuleCat.restrictScalars (inclusion k δ n).toRingHom).obj V

/-- An element of a module, as an element of its restriction. -/
def restrict.of {n : ℕ} {V : ModuleCat.{v} (TL k δ (n + 1))} (x : V) : restrict k δ n V :=
  x

end TL

end TemperleyLiebB
