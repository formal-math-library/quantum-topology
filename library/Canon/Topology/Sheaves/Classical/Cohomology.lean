import Canon.Topology.Sheaves.Classical
import Canon.CategoryTheory.Abelian.DerivedFunctor
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.Topology.Sheaves.Abelian

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat

variable (X : TopCat.{u})

/-- The coefficient presheaf of Čech cohomology with coefficients in an abelian group `Γ`: its
sections over an open `V` are `Γ` when `V` is nonempty and `0` when `V = ∅` (realised as the
functions `PLift (V ≠ ∅) → Γ`), with the identity of `Γ` as restriction between nonempty opens.
It is not a sheaf in general: over a disconnected open it has `Γ`, not `Γ^{π₀}`.
Original citation: Milne, Lectures on Étale Cohomology, Remark 1.2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §7.5.2, up to Lemma 7.5.22.
Catalogue: nt-con-ech-cohomology. -/
def Presheaf.constOnNonempty (Γ : Type u) [AddCommGroup Γ] : X.Presheaf AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (PLift ((V.unop : Opens X) : Set X).Nonempty → Γ)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f h => f ⟨h.down.mono i.unop.le⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

variable {X} in
/-- The Čech cohomology groups `Ȟ^r(𝒰, Γ)` of a family of open sets `𝒰 = (U_i)_{i ∈ ι}` of `X`
(an open covering in the source) with coefficients in an abelian group `Γ`: the `r`th cohomology
of the complex whose `r`th group is the product of copies of `Γ`, one for each `(r+1)`-tuple
`(i₀, …, iᵣ) ∈ ι^{r+1}` with `U_{i₀} ∩ ⋯ ∩ U_{iᵣ} ≠ ∅`, and whose coboundary is the alternating
sum `(dc)(i₀, …, i_{r+1}) = Σ_k (-1)^k c(i₀, …, î_k, …, i_{r+1})`. It is Mathlib's Čech complex
`cechComplexFunctor U` of the presheaf `constOnNonempty X Γ`.
Original citation: Milne, Lectures on Étale Cohomology, Remark 1.2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §7.5.2, up to Lemma 7.5.22.
Catalogue: nt-con-ech-cohomology. -/
noncomputable def cechCohomology {ι : Type u} (U : ι → Opens X) (Γ : Type u) [AddCommGroup Γ]
    (r : ℕ) : AddCommGrpCat.{u} :=
  ((cechComplexFunctor U).obj (Presheaf.constOnNonempty X Γ)).homology r

/-- Sheaf cohomology `H^r(X, -)`: the `r`th right derived functor of the functor of global
sections from sheaves of abelian groups on `X` to abelian groups. For a sheaf `F` with injective
resolution `0 → F → I⁰ → I¹ → ⋯`, `H^r(X, F)` is the `r`th cohomology group of the complex
`I⁰(X) → I¹(X) → I²(X) → ⋯`.
Original citation: Milne, Lectures on Étale Cohomology, p. 10.
See more: Stacks Project, Tag 0712, equation (20.2.0.1); Colliot-Thélène and Skorobogatov, The
Brauer–Grothendieck group, 2.2.1; Anschütz, Lecture notes on étale cohomology.
Catalogue: nt-con-sheaf-cohomology. -/
noncomputable def Sheaf.cohomology (r : ℕ) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op ⊤)).rightDerived r

end TopCat
