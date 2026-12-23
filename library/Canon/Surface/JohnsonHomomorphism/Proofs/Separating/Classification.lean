/-
Separating twists act as conjugates of the model separating twists.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.TwistConjugation
import Canon.Surface.DehnTwist
import Canon.Surface.JohnsonHomomorphism.Proofs.Separating.Sides

/-!
# Separating twists in the free group

In a marking of the group of a surface of type `(g, 1, 0)` in which the boundary circle is the
surface relator, the twist about a separating curve acts as a conjugate, in the stabiliser of the
relator, of the twist about the first `h` handles or of its inverse.

## Main results

* `StableMappingClass.exists_markedAction_eq_conj_sepTwist_of_sides`: a twist with given sides;
* `StableMappingClass.exists_markedAction_eq_conj_sepTwist`: the classification.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The middle of the unit interval. -/
private def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The twist about the core of an annulus with sides has a representative which fixes the outer
side and conjugates the loops of the inner side by the core or its inverse. -/
private theorem exists_rep_of_sides {o : Manifold.Orientation (𝓡∂ 2) S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p))
    {f : diffeoGroup o (∅ : Set S)}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) {A B : Set S} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ p, ((e p ∈ A ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧
      (e p ∈ B ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2))))
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (γ : C(Circle, S)) (hγ : ∀ z, γ z = e (z, half)) :
    ∃ (f' : diffeoGroup o (∅ : Set S)) (η : ℤˣ),
      (QuotientGroup.mk f' : Mod o (∅ : Set S)) = QuotientGroup.mk f ∧
      (∀ x ∈ B, (f' : S ≃ₜ S) x = x) ∧
      ∀ (a : ↥A) (ha : (a : S) = γ 1) (hx : (f' : S ≃ₜ S) (γ 1) = γ 1)
        (p : FundamentalGroup ↥A a),
        mapOfEq ((f' : S ≃ₜ S) : C(S, S)) hx
            (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
          circleClass γ ^ (η : ℤ) * mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p *
            (circleClass γ ^ (η : ℤ))⁻¹ := by
  have hcl : ∀ {T : Set S}, A ∩ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} = T →
      IsClosed (Subtype.val ⁻¹' Tᶜ : Set ↥A) := by
    rintro _ rfl
    have : (Subtype.val ⁻¹' (A ∩ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ : Set ↥A) =
        Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ := by
      ext x
      exact ⟨fun h h' => h ⟨x.2, h'⟩, fun h h' => h h'.2⟩
    rw [this]
    exact hopen.isClosed_compl.preimage continuous_subtype_val
  rcases hσ with rfl | rfl
  · simp only [one_mul, sub_nonpos, sub_nonneg] at hside
    obtain ⟨f', hf', hfix, hconj, -⟩ := exists_twist_rep_lower (o := o) he hsm hbij
      (disjoint_empty _) hfe hfo (A := A) (B := B) (fun p hp => (hside p).1.2 hp)
      (fun p hp => (hside p).2.1 hp) (hcl (by
        ext x
        constructor
        · rintro ⟨hxA, p, ⟨h0, -⟩, rfl⟩
          exact ⟨p, ⟨h0, (hside p).1.1 hxA⟩, rfl⟩
        · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
          exact ⟨(hside p).1.2 h1, p, ⟨h0, by linarith⟩, rfl⟩)) γ hγ
    exact ⟨f', 1, hf', hfix, fun a ha hx p => by
      simpa only [Units.val_one, zpow_one] using hconj a ha hx p⟩
  · simp only [neg_one_mul, neg_nonpos, neg_nonneg, sub_nonpos, sub_nonneg] at hside
    obtain ⟨f', hf', hfix, hconj⟩ := exists_twist_rep_upper (o := o) he hsm hbij
      (disjoint_empty _) hfe hfo (A := A) (B := B) (fun p hp => (hside p).1.2 hp)
      (fun p hp => (hside p).2.1 hp) (hcl (by
        ext x
        constructor
        · rintro ⟨hxA, p, ⟨-, h1⟩, rfl⟩
          exact ⟨p, ⟨(hside p).1.1 hxA, h1⟩, rfl⟩
        · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
          exact ⟨(hside p).1.2 h0, p, ⟨by linarith, h1⟩, rfl⟩)) γ hγ
    exact ⟨f', -1, hf', hfix, fun a ha hx p => by
      simpa only [Units.val_neg, Units.val_one, zpow_neg_one, inv_inv] using hconj a ha hx p⟩

/-- **A twist with given sides in a marking.**  On a surface marked so that the boundary circle is
the surface relator, the right twist along an annulus whose core cuts off a piece of type
`(h, 1, 0)` from a piece of type `(k, 2, 0)` acts as a conjugate in the stabiliser of a power `±1`
of the twist about the first `h` handles. -/
theorem exists_markedAction_eq_conj_sepTwist_of_sides {o : Manifold.Orientation (𝓡∂ 2) S}
    {h k : ℕ} (hS : IsOfType S (h + k) 1 0) {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin (h + k) ⊕ Fin (h + k))) (c : C(Circle, S))
    (hc1 : c 1 = x₀) (hci : Injective c) (hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc1.symm hc1.symm))) =
      surfaceRelator (h + k))
    {e : Circle × Icc (0 : ℝ) 1 → S} (hemb : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p))
    {f : diffeoGroup o (∅ : Set S)}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) {A B : Set S} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ)
    (hcap : A ∩ B = e '' {p | (p.2 : ℝ) = 1 / 2})
    (hside : ∀ p, ((e p ∈ A ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧
      (e p ∈ B ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2))))
    (hAt : IsOfType ↥A h 1 0) (hBt : IsOfType ↥B k 2 0)
    (hpA : ∀ x : ↥A, (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} → ¬ IsPlanarAt x)
    (hpB : ∀ x : ↥B,
      (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} ∪ (𝓡∂ 2).boundary S → ¬ IsPlanarAt x)
    (hrim : ∀ x ∈ (𝓡∂ 2).boundary S, x ∉ A)
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) :
    ∃ (n : ℤˣ) (ν : Surface.Johnson.wordStabilizer (h + k)),
      markedAction hx₀ μ (QuotientGroup.mk f) =
        ((ν * Torelli.sepTwist 0 h (Nat.le_add_right h k) ^ (n : ℤ) * ν⁻¹ :
          Surface.Johnson.wordStabilizer (h + k)) :
            MulAut (FreeGroup (Fin (h + k) ⊕ Fin (h + k)))) := by
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  -- the band
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let band : Circle × ℝ → S := fun p => e (p.1, unitInterval.sigmoid (σ * p.2))
  have hband : IsEmbedding band := hemb.comp
    (IsEmbedding.id.prodMap (Topology.isEmbedding_sigmoid.comp
      (Homeomorph.mulLeft₀ σ hσ0).isEmbedding))
  have hbandr : range band = e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, rfl⟩
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      obtain ⟨s, hs⟩ : (p.2 : ℝ) ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨h0, h1⟩
      refine ⟨(p.1, σ⁻¹ * s), congrArg e (Prod.ext rfl (Subtype.ext ?_))⟩
      show Real.sigmoid (σ * (σ⁻¹ * s)) = p.2
      rw [← mul_assoc, mul_inv_cancel₀ hσ0, one_mul, hs]
  let ψ : (Circle × ℝ) ≃ₜ ↥(e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
    hband.toHomeomorph.trans (Homeomorph.setCongr hbandr)
  have hψ : ∀ p, (ψ p : S) = band p := fun p => rfl
  have hsgn : ∀ s : ℝ, (σ * ((Real.sigmoid (σ * s)) - 1 / 2) ≤ 0 ↔ s ≤ 0) ∧
      (0 ≤ σ * ((Real.sigmoid (σ * s)) - 1 / 2) ↔ 0 ≤ s) := by
    intro s
    have h0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero, one_div]
    rcases hσ with rfl | rfl
    · simp only [one_mul, sub_nonpos, sub_nonneg, ← h0, Real.sigmoid_le_iff, and_self]
    · simp only [neg_one_mul, neg_nonpos, neg_nonneg, sub_nonpos, sub_nonneg, ← h0,
        Real.sigmoid_le_iff, and_self]
  -- the circles
  have hmid : ∀ z : Circle, e (z, half) ∈ A ∧ e (z, half) ∈ B := fun z =>
    ⟨(hside (z, half)).1.2 (by simp [half]), (hside (z, half)).2.2 (by simp [half])⟩
  let γ : C(Circle, S) :=
    ⟨fun z => e (z, half), hsm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let γA : C(Circle, ↥A) := ⟨fun z => ⟨γ z, (hmid z).1⟩, by fun_prop⟩
  let γB : C(Circle, ↥B) := ⟨fun z => ⟨γ z, (hmid z).2⟩, by fun_prop⟩
  have hcB : ∀ z, c z ∈ B := fun z =>
    ((eq_univ_iff_forall.1 hcov) _).resolve_left (hrim _ (hcb z))
  let δ : C(Circle, ↥B) := ⟨fun z => ⟨c z, hcB z⟩, by fun_prop⟩
  have hcore : ∀ z : Circle, γ z ∈ e '' {p | (p.2 : ℝ) = 1 / 2} := fun z => ⟨_, rfl, rfl⟩
  have hmidU : {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ⊆
      {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    intro p (hp : (p.2 : ℝ) = 1 / 2)
    show 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1
    rw [hp]
    norm_num
  obtain ⟨e', ε, y, hy, hyR, hcl, hfst, hlst⟩ := exists_mulEquiv_split hopen ψ.symm hA hB hcov
    (hcap.subset.trans (image_mono hmidU))
    (fun u => by
      obtain ⟨p, rfl⟩ := ψ.surjective u
      rw [hψ, ψ.symm_apply_apply]
      exact (hside _).1.trans (hsgn p.2).1)
    (fun u => by
      obtain ⟨p, rfl⟩ := ψ.surjective u
      rw [hψ, ψ.symm_apply_apply]
      exact (hside _).2.trans (hsgn p.2).2)
    (γA := γA) (γB := γB) (fun z => by
      show γ z = (ψ (z, 0) : S)
      rw [hψ]
      show e (z, half) = e (z, unitInterval.sigmoid (σ * 0))
      refine congrArg (fun u => e (z, u)) (Subtype.ext ?_)
      show (1 / 2 : ℝ) = Real.sigmoid (σ * 0)
      rw [mul_zero, Real.sigmoid_zero, one_div])
    (b := γ 1) rfl rfl (fun z => rfl) hAt hBt (fun z => hpA _ (hcore z))
    (fun z => hpB _ (Or.inl (hcore z))) δ
    (fun z z' hz => hci (congrArg Subtype.val hz)) (fun z => hpB _ (Or.inr (hcb z)))
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => hrim _ (hcb z') (by
      rw [show c z' = γ z from congrArg Subtype.val (hz'.trans hz.symm)]
      exact (hmid z).1))
  obtain ⟨f', η, hf', hfix, hconj⟩ :=
    exists_rep_of_sides hemb.injective hsm hbij hfe hfo hσ hside hopen γ fun z => rfl
  obtain ⟨q, hq⟩ := hy
  -- the basis at the boundary point
  let Q : Path (γ 1) x₀ := (q.map continuous_subtype_val).cast rfl hc1.symm
  have hQ : ∀ t, (f' : S ≃ₜ S) (Q t) = Q t := fun t => hfix _ (q t).2
  have hγ1 : (f' : S ≃ₜ S) (γ 1) = γ 1 := hfix _ (hmid 1).2
  let E := (fundamentalGroupMulEquivOfPath Q).symm.trans e'
  have hE : E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc1.symm hc1.symm))) =
      surfaceRelator (h + k) := by
    have hcls : fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc1.symm hc1.symm)) =
        fundamentalGroupMulEquivOfPath Q
          (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ (rfl : (γB 1 : S) = γ 1) y) := by
      have h1 := mapOfEq_mulEquivOfPath (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, S))
        (rfl : (γB 1 : S) = γ 1) (show (δ 1 : S) = x₀ from hc1) q y
      rw [hq] at h1
      refine Eq.trans ?_ h1
      rw [mapOfEq_apply]
      simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
    rw [hcls, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact hyR
  let ν₀ : MulAut (FreeGroup (Fin (h + k) ⊕ Fin (h + k))) := E.symm.trans μ
  have hν : ν₀ ∈ Surface.Johnson.wordStabilizer (h + k) := by
    show μ (E.symm (surfaceRelator (h + k))) = surfaceRelator (h + k)
    conv_lhs => rw [← hE]
    rw [MulEquiv.symm_apply_apply, hμ]
  refine ⟨ε * η, ⟨ν₀, hν⟩, ?_⟩
  -- the twist in that basis
  let β : MulAut (FreeGroup (Fin (h + k) ⊕ Fin (h + k))) :=
    markedAction hx₀ E (QuotientGroup.mk f)
  have hact : ∀ z, β (e' z) = e' (mapOfEq ((f' : S ≃ₜ S) : C(S, S)) hγ1 z) := by
    intro z
    have hz : e' z = E (fundamentalGroupMulEquivOfPath Q z) := by
      rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    show markedAction hx₀ E (QuotientGroup.mk f) _ = _
    rw [hz, ← hf', markedAction_mk_apply,
      mapOfEq_mulEquivOfPath_self ((f' : S ≃ₜ S) : C(S, S)) hγ1 (f'.2.1.2 x₀ hx₀) Q hQ,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  have hclass : e' (circleClass γ) = firstHandles h k (surfaceRelator h) ^ (ε : ℤ) := by
    rw [← hcl]
    refine congrArg e' ?_
    rw [mapOfEq_apply]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => rfl)))
  have hβ : β = ((Torelli.sepTwist 0 h (Nat.le_add_right h k) ^ ((ε * η : ℤˣ) : ℤ) :
      Surface.Johnson.wordStabilizer (h + k)) : MulAut (FreeGroup (Fin (h + k) ⊕ Fin (h + k)))) :=
    eq_sepTwist_zpow β (ε * η) (fun a => by
      obtain ⟨p, hp⟩ := hfst a
      rw [← hp, hact, hconj (γA 1) rfl hγ1 p, map_mul, map_mul, map_inv, map_zpow, hclass,
        ← zpow_mul, Units.val_mul]) (fun u => by
      obtain ⟨q', hq'⟩ := hlst u
      rw [← hq', hact, mapOfEq_subtype_eq_self rfl _ hγ1 hfix q'])
  refine MulEquiv.ext fun z => ?_
  have h2 : markedAction hx₀ μ (QuotientGroup.mk f) z = ν₀ (β (ν₀⁻¹ z)) := by
    show μ (boundaryAction hx₀ (QuotientGroup.mk f) (μ.symm z)) =
      μ (E.symm (E (boundaryAction hx₀ (QuotientGroup.mk f) (E.symm (E (μ.symm z))))))
    simp only [MulEquiv.symm_apply_apply]
  rw [h2, hβ]
  rfl

/-- **Separating twists in a marking.**  On a surface of type `(g, 1, 0)` marked so that the
boundary circle is the surface relator, the right twist about a curve with disconnected
complement acts as a conjugate in the stabiliser of a power `±1` of the twist about the first `h`
handles, `h ≤ g`. -/
theorem exists_markedAction_eq_conj_sepTwist {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}
    (hS : IsOfType S g 1 0) {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (c : C(Circle, S)) (hc1 : c 1 = x₀)
    (hci : Injective c) (hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc1.symm hc1.symm))) =
      surfaceRelator g)
    {C : Set S} (hC : ¬ IsPreconnected Cᶜ) {φ : Mod o (∅ : Set S)}
    (hφ : IsDehnTwist o ∅ C φ) :
    ∃ (h : ℕ) (hh : h ≤ g) (n : ℤˣ) (ν : Surface.Johnson.wordStabilizer g),
      markedAction hx₀ μ φ = ((ν * Torelli.sepTwist 0 h hh ^ (n : ℤ) * ν⁻¹ :
        Surface.Johnson.wordStabilizer g) : MulAut (FreeGroup (Fin g ⊕ Fin g))) := by
  obtain ⟨e, f, hemb, hsm, hor, -, hC', hfe, hfo, rfl⟩ := hφ
  subst hC'
  have hbij := fun p => AnnulusExtension.bijective_mfderiv_of_preserves hor p
  obtain ⟨h, k, A, B, σ, hσ, rfl, hA, hB, hcov, hcap, hside, hAt, hBt, hpA, hpB, hrim, hopen⟩ :=
    exists_sides_of_annulus o hS hemb.injective hsm hbij hC
  obtain ⟨n, ν, hν⟩ := exists_markedAction_eq_conj_sepTwist_of_sides hS hx₀ μ c hc1 hci hcb hμ
    hemb hsm hbij hfe hfo hσ hA hB hcov hcap hside hAt hBt hpA hpB hrim hopen
  exact ⟨h, Nat.le_add_right h k, n, ν, hν⟩

end StableMappingClass
