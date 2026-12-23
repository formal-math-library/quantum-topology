/-
Tests for the quotient stack of a representation variety.
-/
import Canon.CharacterStack.Basic.Sanity
import Canon.Lemmas.Published5.TrivialPoint
import Canon.Published5.HomQuotientStack

/-!
# Tests for the quotient stack of a representation variety

* for a path-connected space the quotient stack of its fundamental group is the character stack
  (`isEquivalence_toHomQuotientStack`);
* a homomorphism from `Γ` to the points of the group scheme with values in `R` gives a point of the
  quotient stack over `R`; over a map of algebras there is a map between the points of two
  homomorphisms exactly when the image of the first is conjugate to the second
  (`exists_map_eq_iff`), and the automorphisms of the point of a homomorphism over `R` are the
  points of the group scheme that commute with it (`existsUnique_commute`);
* for the free group on a set `ι`, the fundamental group of a surface with punctures, the quotient
  stack is `G ^ ι / G` with the diagonal conjugation action (`exists_map_eq_iff_freeGroup`,
  `existsUnique_isConjEquivariant_freeGroup`);
* for the group with one element the quotient stack is the classifying stack of torsors
  (`isEquivalence_forget`);
* the torsor of a point need not be trivial, also when the homomorphism is (`isEmpty_hom_complex`).
-/

namespace Published5.HomQuotientStack

noncomputable section

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u w

section

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- For a path-connected space `X` with a base point `x`, the quotient stack of the homomorphisms
from the fundamental group at `x` is the character stack of `X`. -/
theorem isEquivalence_toHomQuotientStack {X : Type w} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) : Functor.IsEquivalence (C := (CharacterStack k H X).obj)
      (D := (HomQuotientStack k H (FundamentalGroup X x)).obj) (toHomQuotientStack k H x) :=
  CharacterStack.isEquivalence_toHomQuotientStack k H x

/-- The functor that sends a point of the quotient stack to its torsor. -/
def forget (Γ : Type w) [Group Γ] :
    (HomQuotientStack k H Γ).obj ⥤ (classifyingStack k H).obj where
  obj x := ⟨x.1, x.2.torsor⟩
  map φ := ⟨φ.1, φ.2.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The quotient stack of the homomorphisms from the group with one element is the classifying stack
of the group scheme. -/
theorem isEquivalence_forget (Γ : Type w) [Group Γ] [Subsingleton Γ] :
    (forget k H Γ).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun χ => χ.1) h)⟩
  full := ⟨fun {x y} ψ => ⟨⟨ψ.1, ψ.2, fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one, map_one]⟩, rfl⟩⟩
  essSurj := ⟨fun y => ⟨⟨y.1, ⟨⟨y.2, 1⟩, fun γ => by
    rw [MonoidHom.one_apply, map_one, map_one, mul_one, inv_mul_cancel]⟩⟩, ⟨Iso.refl _⟩⟩⟩

end

section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {Γ : Type w} [Group Γ]

/-- A map from the point of a homomorphism `σ` to the point of a homomorphism `τ` over a map `f` of
algebras gives a point of the group scheme that conjugates `τ` into the image of `σ`: its value at
the unit section. -/
theorem conj_of_isHom {f : R →ₐ[k] S} {σ : Γ →* Points k H R} {τ : Γ →* Points k H S}
    {φ : R ⊗[k] H →ₐ[k] S ⊗[k] H}
    (hφ : HomQuotientPoint.IsHom f (trivialPoint σ) (trivialPoint τ) φ) (γ : Γ) :
    Points.map (Torsor.unitSection.comp φ) (Torsor.universalPoint k H R) * τ γ *
      (Points.map (Torsor.unitSection.comp φ) (Torsor.universalPoint k H R))⁻¹ =
        Points.map f (σ γ) := by
  have h₁ : φ.comp (Torsor.trivialStr k H R) = (Torsor.trivialStr k H S).comp f :=
    AlgHom.ext hφ.1.1
  have h₂ : (Torsor.unitSection.comp φ).comp (Torsor.trivialStr k H R) = f := by
    rw [AlgHom.comp_assoc, h₁, ← AlgHom.comp_assoc, Torsor.unitSection_comp_trivialStr]
    rfl
  have h₃ : Points.map φ (conjugates σ γ) = conjugates τ γ := hφ.2 γ
  have h₄ := congrArg (Points.map (Torsor.unitSection (k := k) (H := H) (R := S))) h₃
  rw [← Points.map_comp, conjugates_apply, conjugates_apply, map_mul, map_mul, map_mul, map_mul,
    map_inv, map_inv, ← Points.map_comp (Torsor.trivialStr k H R), h₂,
    Torsor.map_unitSection_universalPoint, ← Points.map_comp, Torsor.unitSection_comp_trivialStr,
    Points.map_id, inv_one, one_mul, mul_one] at h₄
  rw [← h₄]
  group

/-- Over a map `f : R → S` of algebras there is a map from the point of a homomorphism `σ` to the
point of a homomorphism `τ` exactly when the image of `σ` under `f` is conjugate to `τ`. -/
theorem exists_map_eq_iff (f : R →ₐ[k] S) (σ : Γ →* Points k H R) (τ : Γ →* Points k H S) :
    (∃ φ : of (trivialPoint σ) ⟶ of (trivialPoint τ),
        (HomQuotientStack k H Γ).p.map φ = CommAlgCat.ofHom f) ↔
      ∃ a : Points k H S, ∀ γ, a * τ γ * a⁻¹ = Points.map f (σ γ) := by
  constructor
  · rintro ⟨⟨⟨f', φ⟩, hφ⟩, h⟩
    obtain rfl : f' = CommAlgCat.ofHom f := h
    exact ⟨_, conj_of_isHom hφ⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨(CommAlgCat.ofHom f, _), (isHom_trivialPoint f σ ((Points.map f).comp σ)
      fun _ => rfl).comp ((HomQuotientPoint.isHom_translate_iff _ τ a).2 ha)⟩, rfl⟩

/-- For the free group on a set `ι`, two families of points of the group scheme `G` that are indexed
by `ι` give isomorphic points of the quotient stack exactly when they are conjugate by one point of
`G`: the quotient stack is `G ^ ι / G`, with the diagonal conjugation action. -/
theorem exists_map_eq_iff_freeGroup {ι : Type w} (f : R →ₐ[k] S) (g : ι → Points k H R)
    (h : ι → Points k H S) :
    (∃ φ : of (trivialPoint (FreeGroup.lift g)) ⟶ of (trivialPoint (FreeGroup.lift h)),
        (HomQuotientStack k H (FreeGroup ι)).p.map φ = CommAlgCat.ofHom f) ↔
      ∃ a : Points k H S, ∀ i, a * h i * a⁻¹ = Points.map f (g i) := by
  refine (exists_map_eq_iff f _ _).trans (exists_congr fun a => ⟨fun ha i => ?_, fun ha γ => ?_⟩)
  · have hi := ha (FreeGroup.of i)
    rwa [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at hi
  · have hγ : (MulAut.conj a).toMonoidHom.comp (FreeGroup.lift h) =
        (Points.map f).comp (FreeGroup.lift g) := FreeGroup.ext_hom _ _ fun i => by
      simpa using ha i
    simpa using DFunLike.congr_fun hγ γ

/-- For the free group on a set `ι`, an equivariant map from a torsor to the homomorphisms is a
family of equivariant maps to the group scheme. -/
theorem existsUnique_isConjEquivariant_freeGroup {ι : Type w} (P : Torsor k H R)
    (c : ι → Points k H P.carrier)
    (hc : ∀ i, Points.map P.coact (c i) =
      (Points.of Algebra.TensorProduct.includeRight)⁻¹ *
        Points.map Algebra.TensorProduct.includeLeft (c i) *
          Points.of Algebra.TensorProduct.includeRight) :
    ∃! ρ : FreeGroup ι →* Points k H P.carrier,
      IsConjEquivariant P ρ ∧ ∀ i, ρ (FreeGroup.of i) = c i := by
  refine ⟨FreeGroup.lift c, ⟨fun γ => ?_, fun i => FreeGroup.lift_apply_of⟩, fun ρ hρ =>
    FreeGroup.ext_hom _ _ fun i => (hρ.2 i).trans FreeGroup.lift_apply_of.symm⟩
  have h : (Points.map P.coact).comp (FreeGroup.lift c) =
      (MulAut.conj (Points.of Algebra.TensorProduct.includeRight)⁻¹).toMonoidHom.comp
        ((Points.map Algebra.TensorProduct.includeLeft).comp (FreeGroup.lift c)) :=
    FreeGroup.ext_hom _ _ fun i => by simpa using hc i
  simpa using DFunLike.congr_fun h γ

/-- The automorphisms over `R` of the point of a homomorphism are the points of the group scheme
with values in `R` that commute with its values. -/
theorem existsUnique_commute (ρ : Γ →* Points k H R)
    (φ : of (trivialPoint ρ) ⟶ of (trivialPoint ρ))
    (hφ : (HomQuotientStack k H Γ).p.map φ = 𝟙 (CommAlgCat.of k R)) :
    ∃! a : Points k H R, φ.1.2 = Torsor.translate a ∧ ∀ γ, Commute a (ρ γ) := by
  obtain ⟨⟨f, φ⟩, h⟩ := φ
  obtain rfl : f = 𝟙 _ := hφ
  obtain ⟨a, rfl, -⟩ := Torsor.existsUnique_eq_translate φ h.1
  refine ⟨a, ⟨rfl, fun γ => ?_⟩, fun b hb => Torsor.translate_injective hb.1.symm⟩
  exact mul_inv_eq_iff_eq_mul.1 ((HomQuotientPoint.isHom_translate_iff ρ ρ a).1 h γ)

end

/-- Over the real numbers and for the group of square roots of one, the torsor `Spec ℂ` with the
trivial homomorphism is a point of the quotient stack that has no map to the point of a
homomorphism. -/
theorem isEmpty_hom_complex {Γ : Type w} [Group Γ]
    (ρ : Γ →* Points ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) ℝ) :
    IsEmpty (of (complexPoint Γ) ⟶ of (trivialPoint ρ)) :=
  ⟨fun φ => Torsor.isEmpty_algHom_complexTorsor.false (Torsor.unitSection.comp φ.1.2)⟩

end

end Published5.HomQuotientStack
