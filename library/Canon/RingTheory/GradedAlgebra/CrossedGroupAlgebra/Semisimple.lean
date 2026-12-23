import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.RingTheory.Idempotents

universe w

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L]

def primitiveIdempotents (R : Type*) [CommRing R] : Set R :=
  {e | IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ f : R, IsIdempotentElem f → f * e = 0 ∨ f * e = e}

namespace CrossedGroupAlgebra

def IsSemisimple (𝒜 : π → Submodule K L) : Prop :=
  ∃ (n : ℕ) (e : Fin n → L), CompleteOrthogonalIdempotents e ∧ LinearIndependent K e ∧
    Submodule.span K (Set.range e) = 𝒜 1

def basicIdempotents (𝒜 : π → Submodule K L) : Set L :=
  {e | e ∈ 𝒜 1 ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f ∈ 𝒜 1, IsIdempotentElem f → f * e = 0 ∨ f * e = e}

variable (K) in
def basicSummand (i : L) : Submodule K L :=
  LinearMap.range (LinearMap.mulLeft K i)

def IsSimple (𝒜 : π → Submodule K L) (φ : π →* L ≃ₐ[K] L) : Prop :=
  IsSemisimple 𝒜 ∧ (basicIdempotents 𝒜).Nonempty ∧
    ∀ i ∈ basicIdempotents 𝒜, ∀ j ∈ basicIdempotents 𝒜, ∃ β : π, φ β i = j

def IsNormalized (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L)
    (φ : π →* L ≃ₐ[K] L) : Prop :=
  IsSimple 𝒜 φ ∧ ∀ i ∈ basicIdempotents 𝒜, η i i = 1

end CrossedGroupAlgebra

namespace CrossedGroupAlgebraCat

open CategoryTheory CrossedGroupAlgebra

variable (π K) in
structure PointedNormalizedSimple where
  toCrossed : CrossedGroupAlgebraCat.{w} π K
  isNormalized : IsNormalized toCrossed.grading toCrossed.form toCrossed.action
  basepoint : toCrossed.carrier
  basepoint_mem : basepoint ∈ basicIdempotents toCrossed.grading

namespace PointedNormalizedSimple

instance setoid : Setoid (PointedNormalizedSimple.{w} π K) where
  r p q := ∃ f : p.toCrossed ≅ q.toCrossed, Hom.hom f.hom p.basepoint = q.basepoint
  iseqv :=
    { refl := fun p => ⟨Iso.refl _, rfl⟩
      symm := fun {p q} ⟨f, hf⟩ => ⟨f.symm, by
        rw [← hf]; exact congrArg (fun g => Hom.hom g p.basepoint) f.hom_inv_id⟩
      trans := fun {p q r} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f ≪≫ g, by
        rw [← hg, ← hf]; rfl⟩ }

def moveBasepoint (β : π) (p : PointedNormalizedSimple.{w} π K) :
    PointedNormalizedSimple.{w} π K where
  toCrossed := p.toCrossed
  isNormalized := p.isNormalized
  basepoint := p.toCrossed.action β p.basepoint
  basepoint_mem := by
    obtain ⟨h1, hidem, hne, hprim⟩ := p.basepoint_mem
    set X := p.toCrossed
    have hL1 : ∀ (γ : π) (x : X.carrier), x ∈ X.grading 1 → X.action γ x ∈ X.grading 1 :=
      fun γ x hx => by simpa only [mul_one, mul_inv_cancel] using X.isCrossed.map_mem γ hx
    have hinv : ∀ x, X.action β (X.action β⁻¹ x) = x := fun x => by
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
    refine ⟨hL1 β _ h1, ?_, fun h => hne ((X.action β).injective (h.trans (map_zero _).symm)),
      fun f hf hfi => ?_⟩
    · exact (map_mul (X.action β) _ _).symm.trans (congrArg _ hidem.eq)
    · have hgi : IsIdempotentElem (X.action β⁻¹ f) :=
        (map_mul (X.action β⁻¹) f f).symm.trans (congrArg _ hfi.eq)
      have hf' : f = X.action β (X.action β⁻¹ f) := (hinv f).symm
      rcases hprim _ (hL1 _ _ hf) hgi with h | h
      · left; rw [hf', ← map_mul, h, map_zero]
      · right; rw [hf', ← map_mul, h]

end PointedNormalizedSimple

variable (π K) in
def PointedNormalizedSimpleClasses : Type _ :=
  Quotient (PointedNormalizedSimple.setoid.{w} (π := π) (K := K))

instance : MulAction π (PointedNormalizedSimpleClasses.{w} π K) where
  smul β := Quotient.map (PointedNormalizedSimple.moveBasepoint β) fun _ _ ⟨f, hf⟩ =>
    ⟨f, (Hom.map_action f.hom β _).trans (congrArg _ hf)⟩
  one_smul := Quotient.ind fun p => Quotient.sound ⟨Iso.refl _, by
    show p.toCrossed.action 1 p.basepoint = p.basepoint
    rw [map_one, AlgEquiv.one_apply]⟩
  mul_smul α β := Quotient.ind fun p => Quotient.sound ⟨Iso.refl _, by
    show p.toCrossed.action (α * β) p.basepoint = p.toCrossed.action α (p.toCrossed.action β _)
    rw [map_mul, AlgEquiv.mul_apply]⟩

end CrossedGroupAlgebraCat
