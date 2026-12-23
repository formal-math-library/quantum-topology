import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry

variable (A K : Type u) [CommRing A] [Field K] [Algebra A K]

/-- The coordinate ring `F[c*_M]` of the Knop–Losev Stein factorization: the integral closure
of the subalgebra `A` (the image of `F[c*]`) in the function field `F(M) = K`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.2, eq. (3.21).
Catalogue: rt-con-stein-factorization. -/
abbrev affineSteinFactorization.ring : Subalgebra A K :=
  integralClosure A K

/-- The space `c*_M = Spec F[c*_M]` of the Stein factorization `M → c*_M → c*` of the invariant
moment map, where `F[c*_M]` is the integral closure of `F[c*]` in `F(M)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.2, eq. (3.21).
Catalogue: rt-con-stein-factorization. -/
def affineSteinFactorization : Scheme.{u} :=
  Spec (.of (affineSteinFactorization.ring A K))

namespace affineSteinFactorization

/-- The finite map `c*_M → c*`, `Spec` of the inclusion of `F[c*]` into `F[c*_M]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.2, eq. (3.21).
Catalogue: rt-con-stein-factorization. -/
def toBase : affineSteinFactorization A K ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ring A K)))

/-- For `M = Spec B` normal with function field `K`, the comorphism `F[c*_M] → F[M] = B`: an
element of `K` integral over `A` is integral over `B`, hence lies in `B`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.2, eq. (3.21).
Catalogue: rt-con-stein-factorization. -/
def ringHom (B : Type u) [CommRing B] [IsIntegrallyClosed B] [Algebra A B] [Algebra B K]
    [IsFractionRing B K] [IsScalarTower A B K] : ring A K →ₐ[A] B :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom A B K)
      (IsFractionRing.injective B K)).symm.toAlgHom.comp
    (Subalgebra.inclusion fun x hx => by
      have hA : IsIntegral A x :=
        (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : ring A K)).map (ring A K).val
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hA.tower_top : IsIntegral B x)
      exact ⟨y, hy⟩)

/-- The map `μ̃_G : M = Spec B → c*_M` of the Stein factorization, for `B` integrally closed
with function field `K`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.5.2, eq. (3.21).
Catalogue: rt-con-stein-factorization. -/
def fromSource (B : Type u) [CommRing B] [IsIntegrallyClosed B] [Algebra A B] [Algebra B K]
    [IsFractionRing B K] [IsScalarTower A B K] : Spec (.of B) ⟶ affineSteinFactorization A K :=
  Spec.map (CommRingCat.ofHom (ringHom A K B).toRingHom)

end affineSteinFactorization

end AlgebraicGeometry

namespace CategoryTheory

/-- A sheared ind-coherent sheaf formalism on a category `C` of `G_m`-spaces: a category `D(X)`
(`QC^!(X)^♮`) for each `X`, the `!`-pullback `f^!` and `*`-pushforward `f_*` with
`𝟙^! ≅ 𝟭`, `(f ≫ g)^! ≅ f^! ∘ g^!`, `𝟙_* ≅ 𝟭`, `(f ≫ g)_* ≅ g_* ∘ f_*`, and the dualizing
sheaf `ω_X` with `f^! ω_Y ≅ ω_X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 11.6.5.
Catalogue: rt-def-l-sheaf-twisted-polarization. -/
structure ShearedIndCohFormalism (C : Type u) [Category.{v} C] where
  /-- The sheared category `D(X) = QC^!(X)^♮`. -/
  D : C → Type w
  /-- `D(X)` is a category. -/
  [category : ∀ X, Category.{w} (D X)]
  /-- The `!`-pullback `f^!`. -/
  upperShriek {X Y : C} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The `*`-pushforward `f_*`. -/
  pushStar {X Y : C} (f : X ⟶ Y) : D X ⥤ D Y
  /-- The dualizing sheaf `ω_X`. -/
  dualizing (X : C) : D X
  /-- `𝟙^! ≅ 𝟭`. -/
  upperShriekId (X : C) : upperShriek (𝟙 X) ≅ 𝟭 (D X)
  /-- `(f ≫ g)^! ≅ f^! ∘ g^!`. -/
  upperShriekComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    upperShriek (f ≫ g) ≅ upperShriek g ⋙ upperShriek f
  /-- `𝟙_* ≅ 𝟭`. -/
  pushStarId (X : C) : pushStar (𝟙 X) ≅ 𝟭 (D X)
  /-- `(f ≫ g)_* ≅ g_* ∘ f_*`. -/
  pushStarComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushStar (f ≫ g) ≅ pushStar f ⋙ pushStar g
  /-- `f^! ω_Y ≅ ω_X`. -/
  upperShriekDualizing {X Y : C} (f : X ⟶ Y) : (upperShriek f).obj (dualizing Y) ≅ dualizing X

attribute [instance] ShearedIndCohFormalism.category

namespace ShearedIndCohFormalism

open scoped MonoidalLeftAction

variable {C : Type u} [Category.{v} C] (F : ShearedIndCohFormalism.{w} C) {A X G : C}
  (ΨC : X ⟶ A) (q : X ⟶ G) (exp : F.D A) {E : Type*} [Category E] (unshear : F.D G ≌ E)

/-- The L-sheaf `L_{X̌,Ψ} = ≀ (q_* (Ψ_C)^! exp)` of a twisted polarization `Ǧ ↷ (X̌, Ψ)`: the
sheared exponential sheaf `exp` on `A¹[-1]` pulled back along `Ψ_C : Loc^X̌ → A¹[-1]`, pushed
forward along `q : Loc^X̌ → Loc_Ǧ`, and unsheared by `≀ : QC^!(Loc_Ǧ)^♮ ≌ QC^!(Loc_Ǧ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 11.6.5.
Catalogue: rt-def-l-sheaf-twisted-polarization. -/
def twistedLSheaf : E :=
  unshear.functor.obj ((F.pushStar q).obj ((F.upperShriek ΨC).obj exp))

/-- The normalized L-sheaf `(ε_{1/2}^∨ ⊙ L_{X̌,Ψ})⟨-β_X̌⟩` of a twisted polarization, for the
action of a monoidal category `Q` (`QC(Loc_Ǧ)`) on the target. The argument `twistShift` is
BZSV's shift `⟨n⟩ = Π[n](n/2)`, passed explicitly: an instance `HasShift E ℤ` found by type-class
search is the cohomological shift `[n]`, not `⟨n⟩`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 11.6.5.
Catalogue: rt-def-l-sheaf-twisted-polarization. -/
def normalizedTwistedLSheaf {Q : Type*} [Category Q] [MonoidalCategory Q]
    [MonoidalLeftAction Q E] (twistShift : HasShift E ℤ) (εDual : Q) (β : ℤ) : E :=
  (@shiftFunctor E ℤ _ _ twistShift (-β)).obj (εDual ⊙ₗ F.twistedLSheaf ΨC q exp unshear)

end ShearedIndCohFormalism

end CategoryTheory
