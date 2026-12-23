/-
The holonomy of a positive structure identified with a representation onto the group of a gluing.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Hopfian
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# The holonomy of a structure from a representation onto the group of a gluing

Let `S` and `S₀` be structures of finite volume on one space `X`, and let a finitely generated
group `P` map isomorphically to the group of `S` and onto the group of `S₀`, an element `μ` to
translations by `1` and an element `l` to translations by `τ` and `τ₀`, in some frames.  As
finitely generated groups of Möbius transformations are Hopfian, the second map is an isomorphism
too, and by rigidity an isometry `h` conjugates it to the first.  The translations show that `h`
preserves orientation exactly when `τ = τ₀`, and reverses it exactly when `τ = conj τ₀`.  So an
unoriented homeomorphism with a glued space and the sign of `Im τ₀` give the group of the positive
structure on a knot complement up to an orientation-preserving conjugation.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.exists_conj_of_longitude`
* `VolumeConjecture.Expansion.SmallKnots.exists_moebius_conj_of_im_neg`
* `VolumeConjecture.Expansion.SmallKnots.exists_structure_of_gluing`
-/

noncomputable section

open Hyperbolic MeasureTheory Matrix
open scoped MatrixGroups ComplexConjugate

namespace VolumeConjecture.Expansion.SmallKnots

/-- A Möbius transformation that commutes with the translation by `1` commutes with all. -/
theorem moebius_conj_translation {B : SL(2, ℂ)}
    (h : moebius B * translation 1 * (moebius B)⁻¹ = translation 1) (w : ℂ) :
    moebius B * translation w * (moebius B)⁻¹ = translation w := by
  obtain ⟨T, hT, hT'⟩ : ∃ T : ℂ → SL(2, ℂ), (∀ v, moebius (T v) = translation v) ∧
      ∀ v, (T v).1 = !![1, v; 0, 1] :=
    ⟨fun v => ⟨!![1, v; 0, 1], by simp [det_fin_two]⟩, moebius_translation, fun _ => rfl⟩
  rw [← hT, ← map_inv, ← map_mul, ← map_mul] at h
  rw [← hT, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
  have h1 : moebius ((B * T 1 * B⁻¹)⁻¹ * T 1) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have htr : (B * T 1 * B⁻¹).1.trace = 2 := by
    rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left, hT', Matrix.trace_fin_two]
    simp
    norm_num
  have h2 : B * T 1 = T 1 * B := by
    rcases (moebius_eq_one_iff _).1 h1 with e | e
    · exact mul_inv_eq_iff_eq_mul.1 (inv_mul_eq_one.1 e)
    · exfalso
      have e' := eq_mul_of_inv_mul_eq e
      rw [mul_neg, mul_one] at e'
      have e'' := congrArg (fun M : SL(2, ℂ) => M.1.trace) e'
      simp only [SpecialLinearGroup.coe_neg, Matrix.trace_neg, htr, hT',
        Matrix.trace_fin_two] at e''
      norm_num at e''
  have e00 := congrFun (congrFun (congrArg Subtype.val h2) 0) 0
  have e01 := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
  simp only [SpecialLinearGroup.coe_mul, hT', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01
  congr 1
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, hT', Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;>
    grind

/-- A translation is determined by its vector. -/
theorem translation_injective : Function.Injective translation := fun v w h => by
  have := congrArg UpperHalfSpace.z (DFunLike.congr_fun h (UpperHalfSpace.mk 0 1 one_pos))
  simpa using this

variable {X : Type*} [TopologicalSpace X]

/-- **Identification of the holonomy.** -/
theorem exists_conj_of_longitude (S S₀ : CompleteStructure X) (hS : S.volume ≠ ⊤)
    (hS₀ : S₀.volume ≠ ⊤) (h₀ : S₀.Γ ≤ orientationPreserving) {P : Type*} [Group P] [Group.FG P]
    (ρ : P →* S.Γ) (hρ : Function.Bijective ρ) (ρ₀ : P →* S₀.Γ) (hρ₀ : Function.Surjective ρ₀)
    {μ l : P} {a b : SL(2, ℂ)} {τ τ₀ : ℂ}
    (hμ : (ρ μ).1 = moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ l).1 = moebius a * translation τ * (moebius a)⁻¹)
    (hμ₀ : (ρ₀ μ).1 = moebius b * translation 1 * (moebius b)⁻¹)
    (hl₀ : (ρ₀ l).1 = moebius b * translation τ₀ * (moebius b)⁻¹) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ x, (ρ x).1 = h * (ρ₀ x).1 * h⁻¹) ∧
      S.Γ = S₀.Γ.map (MulAut.conj h).toMonoidHom ∧
      ((∃ A, h = moebius A) ∧ τ = τ₀ ∨
        (∃ A, h = moebius A * reflection) ∧ τ = conj τ₀) := by
  -- both maps are isomorphisms
  obtain ⟨θ₀⟩ := S₀.isUniformizingGroup.nonempty_mulEquiv S.isUniformizingGroup
  let η : S₀.Γ ≃* P := (((otherGroupEquiv S₀.Γ).trans θ₀).trans (otherGroupEquiv S.Γ).symm).trans
    (MulEquiv.ofBijective ρ hρ).symm
  have hfg : S₀.Γ.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    exact Group.fg_of_surjective hρ₀
  have hinj : Function.Injective ρ₀ := by
    have h := injective_of_surjective_of_le_orientationPreserving hfg h₀
      (f := ρ₀.comp η.toMonoidHom) (hρ₀.comp η.surjective)
    intro x y hxy
    obtain ⟨x, rfl⟩ := η.surjective x
    obtain ⟨y, rfl⟩ := η.surjective y
    rw [h hxy]
  let θ : S₀.Γ ≃* S.Γ :=
    (MulEquiv.ofBijective ρ₀ ⟨hinj, hρ₀⟩).symm.trans (MulEquiv.ofBijective ρ hρ)
  obtain ⟨h, hh⟩ := exists_conj_of_mulEquiv S₀ S hS₀ hS θ
  have hx : ∀ x, (ρ x).1 = h * (ρ₀ x).1 * h⁻¹ := fun x => by
    have e := hh (ρ₀ x)
    simp only [θ, MulEquiv.trans_apply] at e
    rwa [show (MulEquiv.ofBijective ρ₀ ⟨hinj, hρ₀⟩).symm (ρ₀ x) = x from
      (MulEquiv.ofBijective ρ₀ ⟨hinj, hρ₀⟩).symm_apply_apply x] at e
  refine ⟨h, hx, ?_, ?_⟩
  · ext γ
    refine ⟨fun hγ => ?_, ?_⟩
    · obtain ⟨x, hx'⟩ := hρ.2 ⟨γ, hγ⟩
      exact ⟨(ρ₀ x).1, (ρ₀ x).2, (hx x).symm.trans (congrArg Subtype.val hx')⟩
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨x, hx'⟩ := hρ₀ ⟨β, hβ⟩
      have e := congrArg Subtype.val hx'
      simp only at e
      show h * β * h⁻¹ ∈ S.Γ
      rw [← e, ← hx]
      exact (ρ x).2
  -- the isometry in the two frames fixes the translation by one
  set k := (moebius a)⁻¹ * h * moebius b with hk
  have conjk : ∀ {y : P} {v w : ℂ}, (ρ y).1 = moebius a * translation v * (moebius a)⁻¹ →
      (ρ₀ y).1 = moebius b * translation w * (moebius b)⁻¹ →
      k * translation w * k⁻¹ = translation v := fun {y v w} e e₀ => by
    have e' := hx y
    rw [e, e₀] at e'
    rw [hk, show translation v =
      (moebius a)⁻¹ * (moebius a * translation v * (moebius a)⁻¹) * moebius a by group, e']
    group
  have hk1 := conjk hμ hμ₀
  have hkl := conjk hl hl₀
  obtain ⟨B, hB | hB⟩ := exists_moebius_eq_or_eq_mul_reflection k
  · left
    refine ⟨⟨a * B * b⁻¹, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_inv, ← hB, hk]
      group
    · rw [hB] at hk1 hkl
      rw [moebius_conj_translation hk1] at hkl
      exact (translation_injective hkl).symm
  · right
    have hconj : ∀ w, k * translation w * k⁻¹ =
        moebius B * translation (conj w) * (moebius B)⁻¹ := fun w => by
      rw [hB, ← reflection_mul_translation_mul_reflection, _root_.mul_inv_rev, reflection_inv]
      group
    refine ⟨⟨a * B * SpecialLinearGroup.map (starRingEnd ℂ) b⁻¹, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, ← reflection_mul_moebius_mul_reflection, map_inv,
        show h = moebius a * k * (moebius b)⁻¹ by rw [hk]; group, hB]
      simp only [mul_assoc, reflection_mul_reflection, mul_one]
    · rw [hconj, map_one] at hk1
      rw [hconj, moebius_conj_translation hk1] at hkl
      exact (translation_injective hkl).symm

/-- If the two translations of the longitude point below the real axis, the group of `S` is
conjugate to that of `S₀` by a Möbius transformation. -/
theorem exists_moebius_conj_of_im_neg (S S₀ : CompleteStructure X) (hS : S.volume ≠ ⊤)
    (hS₀ : S₀.volume ≠ ⊤) (h₀ : S₀.Γ ≤ orientationPreserving) {P : Type*} [Group P] [Group.FG P]
    (ρ : P →* S.Γ) (hρ : Function.Bijective ρ) (ρ₀ : P →* S₀.Γ) (hρ₀ : Function.Surjective ρ₀)
    {μ l : P} {a b : SL(2, ℂ)} {τ τ₀ : ℂ}
    (hμ : (ρ μ).1 = moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ l).1 = moebius a * translation τ * (moebius a)⁻¹)
    (hμ₀ : (ρ₀ μ).1 = moebius b * translation 1 * (moebius b)⁻¹)
    (hl₀ : (ρ₀ l).1 = moebius b * translation τ₀ * (moebius b)⁻¹)
    (hτ : τ.im < 0) (hτ₀ : τ₀.im < 0) :
    ∃ A : SL(2, ℂ), S.Γ = S₀.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨h, -, hΓ, ⟨⟨A, rfl⟩, -⟩ | ⟨-, e⟩⟩ :=
    exists_conj_of_longitude S S₀ hS hS₀ h₀ ρ hρ ρ₀ hρ₀ hμ hl hμ₀ hl₀
  · exact ⟨A, hΓ⟩
  · exfalso
    rw [e, Complex.conj_im] at hτ
    linarith

open Canon (IdealGluing) in
open Canon.UpperHalfSpace3 (hyperbolicMeasure) in
/-- A homeomorphism with glued tetrahedra of finite volume gives a structure with the group of
the pairings, of finite volume. -/
theorem exists_structure_of_gluing {ι : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {D : IdealGluing ι} (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (e : X ≃ₜ Quot D.Glue)
    (hfin : ∀ i, hyperbolicMeasure (Canon.IdealTetrahedron.cell (D.vertex i)) ≠ ⊤) :
    ∃ S₀ : CompleteStructure X, otherGroup S₀.Γ = D.group ∧ S₀.Γ ≤ orientationPreserving ∧
      S₀.volume ≠ ⊤ := by
  obtain ⟨S₀, hS₀⟩ := CompleteStructure.exists_otherGroup_eq
    ((IdealGluing.isUniformizingGroup hD hp).congr
      (IdealGluing.gluedHomeomorph hD hp).symm |>.congr e.symm)
  refine ⟨S₀, hS₀, fun γ hγ => ?_, ?_⟩
  · have h1 : isometryGroupEquiv γ ∈ D.group := hS₀ ▸ Subgroup.mem_map_of_mem _ hγ
    have h2 : D.group ≤ Canon.UpperHalfSpace3.toIsometryEquiv.range := by
      rw [IdealGluing.group, Subgroup.closure_le]
      rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨g, hg⟩ := h2 h1
    exact ⟨g, isometryGroupEquiv.injective ((isometryGroupEquiv_moebius g).trans hg)⟩
  · have hs := hS₀ ▸ IdealGluing.isFundamentalDomain_cells hD hp
    rw [S₀.volume_eq_hyperbolicMeasure hs, IdealGluing.hyperbolicMeasure_cells hD hp]
    exact ENNReal.sum_ne_top.2 fun i _ => hfin i

end VolumeConjecture.Expansion.SmallKnots

end
