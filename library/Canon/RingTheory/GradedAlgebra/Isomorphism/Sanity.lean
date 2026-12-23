import Canon.RingTheory.GradedAlgebra.Isomorphism
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Prod
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Tests for isomorphisms of graded rings

The identity and composites of isomorphisms are isomorphisms, an isomorphism is a bijection that
maps each degree onto that degree, the diagonal and the projection of `ℤ × ℤ` are none, and
neither is the identity from a smaller grading to a larger one, although it is bijective.
Between two gradings an isomorphism is the same as a bijective homomorphism, and as a ring
isomorphism that keeps every degree.  For the grading of a polynomial ring by total degree,
scaling the variable is an isomorphism exactly when the factor is a unit.
-/

namespace GradedRingIsomorphismSanity

variable {ι A B C σ τ ψ : Type*} [Semiring A] [Semiring B] [Semiring C] [SetLike σ A]
  [SetLike τ B] [SetLike ψ C] {𝒜 : ι → σ} {ℬ : ι → τ} {𝒞 : ι → ψ}

/-- The identity is an isomorphism. -/
theorem isIsomorphism_id (f : GradedRingHom 𝒜 𝒜) (hf : ∀ a, f a = a) : f.IsIsomorphism :=
  ⟨f, fun a => by rw [hf, hf], fun a => by rw [hf, hf]⟩

/-- An isomorphism is the same as a bijection that maps each degree onto that degree. -/
theorem isIsomorphism_iff (f : GradedRingHom 𝒜 ℬ) :
    f.IsIsomorphism ↔ Function.Bijective f ∧ ∀ i, f '' (𝒜 i : Set A) = ℬ i := by
  constructor
  · rintro ⟨g, hl, hr⟩
    refine ⟨⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩, fun i => ?_⟩
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => f.map_mem ha) fun b hb => ?_
    exact ⟨g b, g.map_mem hb, hr b⟩
  · rintro ⟨hb, hi⟩
    refine ⟨{ toRingHom := ((RingEquiv.ofBijective f.toRingHom hb).symm : B →+* A)
              map_mem := fun {i y} hy => ?_ }, fun a => ?_, fun b => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (hi i).symm.subset hy
      show (RingEquiv.ofBijective f.toRingHom hb).symm (f a) ∈ 𝒜 i
      rw [← GradedRingHom.coe_toRingHom, ← RingEquiv.ofBijective_apply f.toRingHom hb a,
        RingEquiv.symm_apply_apply]
      exact ha
    · exact (RingEquiv.ofBijective f.toRingHom hb).symm_apply_apply a
    · exact (RingEquiv.ofBijective f.toRingHom hb).apply_symm_apply b

/-- A composite of isomorphisms is an isomorphism. -/
theorem isIsomorphism_comp (f : GradedRingHom 𝒜 ℬ) (g : GradedRingHom ℬ 𝒞)
    (h : GradedRingHom 𝒜 𝒞) (hh : ∀ a, h a = g (f a)) (hf : f.IsIsomorphism)
    (hg : g.IsIsomorphism) : h.IsIsomorphism := by
  rw [isIsomorphism_iff] at hf hg ⊢
  have e : (h : A → C) = g ∘ f := funext hh
  rw [e]
  exact ⟨hg.1.comp hf.1, fun i => by rw [Set.image_comp, hf.2 i, hg.2 i]⟩

/-- The grading in which every part is everything. -/
def all (R : Type*) [CommRing R] : ℕ → Submodule ℤ R := fun _ => ⊤

/-- The grading in which every part is zero. -/
def none (R : Type*) [CommRing R] : ℕ → Submodule ℤ R := fun _ => ⊥

/-- The diagonal of `ℤ × ℤ` has a one-sided inverse only. -/
theorem not_isIsomorphism_diag :
    ¬ ({ toRingHom := (RingHom.id ℤ).prod (RingHom.id ℤ)
         map_mem := fun _ => Submodule.mem_top } :
        GradedRingHom (all ℤ) (all (ℤ × ℤ))).IsIsomorphism := fun ⟨g, _, hr⟩ => by
  have h := hr (0, 1)
  exact absurd ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)) (by decide)

/-- The first projection of `ℤ × ℤ` has a one-sided inverse only. -/
theorem not_isIsomorphism_fst :
    ¬ ({ toRingHom := RingHom.fst ℤ ℤ
         map_mem := fun _ => Submodule.mem_top } :
        GradedRingHom (all (ℤ × ℤ)) (all ℤ)).IsIsomorphism := fun ⟨g, hl, _⟩ =>
  absurd ((hl (0, 1)).symm.trans (hl (0, 0))) (by decide)

/-- The identity of `ℤ` from the zero parts to the parts that are everything is bijective, yet no
isomorphism. -/
theorem not_isIsomorphism_enlarge :
    ¬ ({ toRingHom := RingHom.id ℤ
         map_mem := fun _ => Submodule.mem_top } :
        GradedRingHom (none ℤ) (all ℤ)).IsIsomorphism := fun ⟨g, _, hr⟩ => by
  have h : g 1 = 0 := (Submodule.mem_bot ℤ).1 (g.map_mem (i := 0) Submodule.mem_top)
  exact zero_ne_one ((hr 1).symm.trans (congrArg _ h)).symm

section Gradings

variable {κ : Type*} [DecidableEq κ] [AddMonoid κ] {P Q υ ω : Type*} [Semiring P] [Semiring Q]
  [SetLike υ P] [SetLike ω Q] [AddSubmonoidClass υ P] [AddSubmonoidClass ω Q]
  {GP : κ → υ} {GQ : κ → ω} [GradedRing GP] [GradedRing GQ]

/-- The source's setting: between graded rings an isomorphism is the same as a bijective
homomorphism of graded rings. -/
theorem isIsomorphism_iff_bijective (f : GradedRingHom GP GQ) :
    f.IsIsomorphism ↔ Function.Bijective f := by
  refine ⟨fun h => ((isIsomorphism_iff f).1 h).1, fun hb => (isIsomorphism_iff f).2
    ⟨hb, fun i => ?_⟩⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => f.map_mem ha) fun b hb' => ?_
  obtain ⟨a, rfl⟩ := hb.2 b
  refine ⟨_, (DirectSum.decompose GP a i).2, ?_⟩
  rw [GradedRingHom.map_directSumDecompose]
  exact DirectSum.decompose_of_mem_same GQ hb'

omit [DecidableEq κ] [AddMonoid κ] [AddSubmonoidClass υ P] [AddSubmonoidClass ω Q] [GradedRing GP]
  [GradedRing GQ] in
/-- The graded rings are isomorphic as graded rings exactly when a ring isomorphism keeps every
degree in both directions. -/
theorem exists_isIsomorphism_iff :
    (∃ f : GradedRingHom GP GQ, f.IsIsomorphism) ↔
      ∃ e : P ≃+* Q, ∀ i a, e a ∈ GQ i ↔ a ∈ GP i := by
  constructor
  · rintro ⟨f, g, hl, hr⟩
    refine ⟨{ toFun := f, invFun := g, left_inv := hl, right_inv := hr,
              map_mul' := map_mul f, map_add' := map_add f }, fun i a => ⟨fun h => ?_, f.map_mem⟩⟩
    exact hl a ▸ g.map_mem h
  · rintro ⟨e, he⟩
    refine ⟨{ toRingHom := e, map_mem := fun h => (he _ _).2 h },
      { toRingHom := e.symm, map_mem := fun h => (he _ _).1 ?_ }, e.symm_apply_apply,
      e.apply_symm_apply⟩
    exact (e.apply_symm_apply _).symm ▸ h

end Gradings

/-- The inverse of an isomorphism is an isomorphism, and it is the only inverse. -/
theorem isIsomorphism_inverse (f : GradedRingHom 𝒜 ℬ) (hf : f.IsIsomorphism) :
    ∃! g : GradedRingHom ℬ 𝒜, g.IsIsomorphism ∧ (∀ a, g (f a) = a) ∧ ∀ b, f (g b) = b := by
  obtain ⟨g, hl, hr⟩ := hf
  refine ⟨g, ⟨⟨f, hr, hl⟩, hl, hr⟩, fun g' hg' => DFunLike.ext g' g fun b => ?_⟩
  conv_lhs => rw [← hr b]
  rw [hg'.2.1]

section Polynomial

open MvPolynomial

/-- Scaling the variable keeps homogeneous polynomials homogeneous. -/
theorem aeval_homogeneous (c : ℤ) (i : ℕ) (p : MvPolynomial (Fin 1) ℤ)
    (hp : p ∈ homogeneousSubmodule (Fin 1) ℤ i) :
    (aeval fun j : Fin 1 => MvPolynomial.C c * X j) p ∈ homogeneousSubmodule (Fin 1) ℤ i := by
  have h : (aeval (fun j : Fin 1 => MvPolynomial.C c * X j) p).IsHomogeneous (1 * i) :=
    MvPolynomial.IsHomogeneous.aeval ((mem_homogeneousSubmodule i p).1 hp) _ fun j => by
      simpa using (isHomogeneous_C (Fin 1) c).mul (isHomogeneous_X ℤ j)
  rw [one_mul] at h
  exact (mem_homogeneousSubmodule i _).2 h

/-- The multiplication of the variables by a constant, on the polynomial ring over `ℤ` graded by
total degree. -/
noncomputable def scale (c : ℤ) : GradedRingHom
    (homogeneousSubmodule (Fin 1) ℤ) (homogeneousSubmodule (Fin 1) ℤ) where
  toRingHom := (aeval fun j : Fin 1 => MvPolynomial.C c * X j).toRingHom
  map_mem := fun {i p} hp => aeval_homogeneous c i p hp

/-- The coefficient of the variable is multiplied by the factor. -/
theorem scale_X (c : ℤ) (j : Fin 1) : scale c (X j) = MvPolynomial.C c * X j :=
  aeval_X _ j

/-- Changing the sign of the variable is an isomorphism of the graded polynomial ring. -/
theorem isIsomorphism_scale_neg_one : (scale (-1)).IsIsomorphism := by
  have e : (aeval fun j : Fin 1 => MvPolynomial.C (-1 : ℤ) * X j).comp
      (aeval fun j : Fin 1 => MvPolynomial.C (-1 : ℤ) * X j) =
        AlgHom.id ℤ (MvPolynomial (Fin 1) ℤ) := algHom_ext fun j => by simp
  have h : ∀ p, scale (-1) (scale (-1) p) = p := fun p => by
    have := AlgHom.congr_fun e p
    exact this
  exact ⟨scale (-1), h, h⟩

/-- Doubling the variable is injective and keeps degrees, but over `ℤ` it is no isomorphism. -/
theorem not_isIsomorphism_scale_two : ¬ (scale 2).IsIsomorphism := by
  rintro ⟨g, -, hr⟩
  have h := congrArg (eval₂Hom (Int.castRingHom (ZMod 2)) fun _ : Fin 1 => (1 : ZMod 2))
    (hr (X 0))
  have hz : ∀ p, eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ : Fin 1 => (1 : ZMod 2)) (scale 2 p) =
      eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ : Fin 1 => (0 : ZMod 2)) p := fun p => by
    refine RingHom.congr_fun (f := (eval₂Hom (Int.castRingHom (ZMod 2))
      fun _ : Fin 1 => (1 : ZMod 2)).comp (scale 2).toRingHom) ?_ p
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [scale]
    · simp [scale]
      rfl
  have h0 : eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ : Fin 1 => (0 : ZMod 2)) (g (X 0)) = 0 := by
    have hg : (g (X 0)).IsHomogeneous 1 :=
      (mem_homogeneousSubmodule 1 _).1 (g.map_mem ((mem_homogeneousSubmodule 1 _).2
        (isHomogeneous_X ℤ 0)))
    refine (eval₂_zero_apply (Int.castRingHom (ZMod 2)) _).trans ?_
    rw [constantCoeff_eq, hg.coeff_eq_zero (by simp)]
    exact map_zero _
  rw [hz, h0] at h
  exact absurd (h.trans (eval₂Hom_X' _ _ _)) (by decide)

/-- Polynomials of degree at most `d`: an increasing family of parts, which is no grading. -/
noncomputable def upTo (d : ℕ) : Submodule ℤ (MvPolynomial (Fin 1) ℤ) :=
  ⨆ k ≤ d, homogeneousSubmodule (Fin 1) ℤ k

/-- Read from the parts of exact degree to the parts of degree at most `d`, the identity of the
polynomial ring is bijective and keeps degrees, yet it is no isomorphism. -/
theorem not_isIsomorphism_filtration :
    ¬ ({ toRingHom := RingHom.id _
         map_mem := fun {d _} h => le_iSup₂ (f := fun k (_ : k ≤ d) =>
           homogeneousSubmodule (Fin 1) ℤ k) d le_rfl h } :
        GradedRingHom (homogeneousSubmodule (Fin 1) ℤ) upTo).IsIsomorphism := fun ⟨g, hl, _⟩ => by
  have h1 : (1 : MvPolynomial (Fin 1) ℤ) ∈ upTo 1 :=
    le_iSup₂ (f := fun k (_ : k ≤ 1) => homogeneousSubmodule (Fin 1) ℤ k) 0 zero_le_one
      (isHomogeneous_one _ _)
  have h2 : g 1 ∈ homogeneousSubmodule (Fin 1) ℤ 1 := g.map_mem h1
  have h3 : (1 : MvPolynomial (Fin 1) ℤ).IsHomogeneous 1 := (show g 1 = 1 from hl 1) ▸ h2
  exact absurd (h3.inj_right (isHomogeneous_one _ _) one_ne_zero) one_ne_zero

end Polynomial

end GradedRingIsomorphismSanity
