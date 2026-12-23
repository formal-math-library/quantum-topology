import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.IdealCycle
import Canon.Lemmas.FurtherNotions.IdealDegree.Prism
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.SignedCount

/-!
# Weights of straight simplices that cancel away from the ends

Weights of finitely many straight tetrahedra of hyperbolic space are balanced over a subset of a
hyperbolic manifold if on every triangle that meets the subset the weights of the tetrahedra with a
translate of this triangle as a given face cancel.  Real balanced weights are combinations of
integral ones.  Over the complement of the ends, integral balanced weights give a relative cycle,
and moving the vertices to infinity does not change the signed count of a point outside the ends.

## Main definitions and results

* `KashaevVolumeConjecture.RepresentationVolume.IsBalanced`
* `KashaevVolumeConjecture.RepresentationVolume.exists_integral_weights`
* `KashaevVolumeConjecture.RepresentationVolume.IsBalanced.range_subset_ends`
* `KashaevVolumeConjecture.RepresentationVolume.IsBalanced.ae_sum_signedCount_eq`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure MeasureTheory
  FurtherNotions.IdealDegree SingularSubdivision CuspChains
  Hyperbolic.CompleteStructure.IsCuspCoordinates Manifold3.Straighten
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

/-- **Real weights as combinations of integral ones.** The integral weights satisfy every relation
of the real ones. -/
theorem exists_integral_weights {β : Type*} (T : Finset β) (w : β → ℝ) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (n : Fin m → β → ℤ), (∀ v ∈ T, w v = ∑ j, r j * n j v) ∧
      ∀ P ⊆ T, ∑ v ∈ P, w v = 0 → ∀ j, ∑ v ∈ P, n j v = 0 := by
  classical
  let M : Submodule ℤ ℝ := Submodule.span ℤ (T.image w : Set ℝ)
  have hM : Module.Finite ℤ M := Module.Finite.span_finset ℤ _
  let b := Module.finBasis ℤ M
  let u : β → M := fun v => if hv : v ∈ T then
    ⟨w v, Submodule.subset_span (mem_coe.2 (mem_image_of_mem w hv))⟩ else 0
  have hu : ∀ v ∈ T, (u v : ℝ) = w v := fun v hv => by simp [u, hv]
  refine ⟨_, fun j => b j, fun j v => b.repr (u v) j, fun v hv => ?_, fun P hP h0 j => ?_⟩
  · rw [← hu v hv, ← congrArg Subtype.val (b.sum_repr (u v)), AddSubmonoidClass.coe_finsetSum]
    exact sum_congr rfl fun j _ => by
      rw [SetLike.val_smul, zsmul_eq_mul, mul_comm]
  · have h1 : ∑ v ∈ P, u v = 0 := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum, sum_congr rfl fun v hv => hu v (hP hv), h0]
      rfl
    have h2 := congrArg (fun x => b.repr x j) h1
    simpa using h2

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : Set X}
  {T : Finset (Fin 4 → UpperHalfSpace)}

open Classical in
/-- The weights of straight tetrahedra cancel on every triangle that meets a subset of the
manifold. -/
def IsBalanced (S : CompleteStructure X) (K : Set X) {A : Type*} [AddCommMonoid A]
    (T : Finset (Fin 4 → UpperHalfSpace)) (w : (Fin 4 → UpperHalfSpace) → A) : Prop :=
  ∀ (i : Fin 4) (a : Fin 3 → UpperHalfSpace), (∃ t, S.proj (straightSimplex a t) ∈ K) →
    ∑ v ∈ T with ∃ γ : S.Γ, γ • a = v ∘ i.succAbove, w v = 0

/-- The sum of an invariant function over the faces of balanced weights vanishes. -/
theorem IsBalanced.sum_smul_eq_zero {w : (Fin 4 → UpperHalfSpace) → ℤ} (hw : IsBalanced S K T w)
    {B : Type*} [AddCommGroup B] {f : (Fin 3 → UpperHalfSpace) → B}
    (hf : ∀ (γ : S.Γ) a, f (γ • a) = f a)
    (hf₀ : ∀ a, (∀ t, S.proj (straightSimplex a t) ∉ K) → f a = 0) (i : Fin 4) :
    ∑ v ∈ T, w v • f (v ∘ i.succAbove) = 0 := by
  classical
  let o : (Fin 4 → UpperHalfSpace) → MulAction.orbitRel.Quotient S.Γ (Fin 3 → UpperHalfSpace) :=
    fun v => Quotient.mk'' (v ∘ i.succAbove)
  have ho : ∀ v v₀, o v = o v₀ ↔ ∃ γ : S.Γ, γ • (v₀ ∘ i.succAbove) = v ∘ i.succAbove :=
    fun v v₀ => Quotient.eq''.trans MulAction.orbitRel_apply
  rw [← sum_fiberwise_of_maps_to (t := T.image o) fun v hv => mem_image_of_mem o hv]
  refine sum_eq_zero fun y hy => ?_
  obtain ⟨v₀, -, rfl⟩ := mem_image.1 hy
  have h1 : ∀ v ∈ T.filter fun v => o v = o v₀,
      w v • f (v ∘ i.succAbove) = w v • f (v₀ ∘ i.succAbove) := fun v hv => by
    obtain ⟨γ, hγ⟩ := (ho v v₀).1 (mem_filter.1 hv).2
    rw [← hγ, hf]
  rw [sum_congr rfl h1, ← sum_smul]
  by_cases h : ∃ t, S.proj (straightSimplex (v₀ ∘ i.succAbove) t) ∈ K
  · rw [filter_congr fun v _ => ho v v₀, hw i _ h, zero_smul]
  · rw [hf₀ _ fun t ht => h ⟨t, ht⟩, smul_zero]

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- Balanced weights over the complement of the ends give a relative cycle. -/
theorem IsBalanced.range_subset_ends (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {w : (Fin 4 → UpperHalfSpace) → ℤ} :
    letI := cuspAction hΓ
    IsBalanced S ((h.ballSystem hΓ).ends (projMap S))ᶜ T w →
    ∀ τ ∈ (sbdry X 2 (∑ v ∈ T, w v • straightChain S v)).support,
      Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S) := by
  let _ := cuspAction hΓ
  intro hw
  let Q := (Finsupp.supported ℤ ℤ
    {τ : C(Splx 2, X) | Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)}).mkQ
  refine (Submodule.Quotient.mk_eq_zero _).1 (?_ : Q _ = 0)
  have key := hw.sum_smul_eq_zero (f := fun a => Q (straightChain S a))
    (fun γ a => congrArg Q (straightChain_smul γ a)) fun a ha =>
      (Submodule.Quotient.mk_eq_zero _).2 (Finsupp.single_mem_supported ℤ 1 (by
        rintro _ ⟨t, rfl⟩
        exact not_not.1 (ha t)))
  simp only [map_sum, map_smul, sbdry_straightChain, smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp only [smul_comm (w _) _ (Q _)]
  rw [← smul_sum, key i, smul_zero]

/-- **Moving the vertices to infinity does not change the signed count** of balanced weights outside
the ends. -/
theorem IsBalanced.ae_sum_signedCount_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {w : (Fin 4 → UpperHalfSpace) → ℤ} {θ : UpperHalfSpace → OnePoint ℂ} :
    letI := infinityAction hΓ
    letI := cuspAction hΓ
    (∀ (γ : S.Γ) y, θ (γ • y) = γ • θ y) → (∀ p, ∀ y ∈ h.above hΓ 2 p, θ y = p.1) →
    IsBalanced S ((h.ballSystem hΓ).ends (projMap S))ᶜ T w →
    ∀ᵐ q : UpperHalfSpace, S.proj q ∉ (h.ballSystem hΓ).ends (projMap S) →
      ∑ v ∈ T, w v * signedCount S (infinityVector ∘ θ ∘ v) q =
        ∑ v ∈ T, w v * signedCount S (ofPoint ∘ v) q := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hθ hθ₀ hw
  classical
  set E := (h.ballSystem hΓ).ends (projMap S)
  let G := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
  let F : (Fin 4 → {v : Space // v ∈ causal ∧ v ≠ 0}) → UpperHalfSpace → ℤ := fun u q =>
    if S.proj q ∈ E then 0 else signedCount S (fun i => (u i).1) q
  have hV : ∀ u : Fin 5 → {v : Space // v ∈ causal ∧ v ≠ 0},
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • G (F (u ∘ i.succAbove)) = 0 := fun u => by
    simp only [← map_zsmul, ← map_sum]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [ae_sum_signedCount_eq_zero S fun i => (u i).2] with q hq
    rw [Finset.sum_apply]
    by_cases hqE : S.proj q ∈ E
    · exact sum_eq_zero fun i _ => by simp [F, hqE]
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) hq
      simp only [F, if_neg hqE, Pi.smul_apply, smul_eq_mul]
      rfl
  have hF : ∀ (γ : S.Γ) (u u' : Fin 4 → {v : Space // v ∈ causal ∧ v ≠ 0}),
      (∀ i, ∃ κ : ℝ, 0 < κ ∧ S.linearAction hΓ γ (u i).1 = κ • (u' i).1) → F u' = F u :=
    fun γ u u' hu => by
      choose κ hκ e using hu
      funext q
      simp only [F, signedCount_congr hΓ γ hκ e]
  let P : UpperHalfSpace → {v : Space // v ∈ causal ∧ v ≠ 0} := fun y =>
    ⟨ofPoint y, future_subset_causal (ofPoint_mem_future y),
      fun h0 => zero_notMem_future (h0 ▸ ofPoint_mem_future y)⟩
  let Q : UpperHalfSpace → {v : Space // v ∈ causal ∧ v ≠ 0} := fun y =>
    ⟨infinityVector (θ y), infinityVector_mem_causal _⟩
  have hP : ∀ (γ : S.Γ) y, ∃ κ : ℝ, 0 < κ ∧
      S.linearAction hΓ γ (P y).1 = κ • (P (γ • y)).1 := fun γ y =>
    ⟨1, one_pos, (S.linearAction_ofPoint hΓ γ y).trans (one_smul ℝ _).symm⟩
  have hQ : ∀ (γ : S.Γ) y, ∃ κ : ℝ, 0 < κ ∧
      S.linearAction hΓ γ (Q y).1 = κ • (Q (γ • y)).1 := fun γ y => by
    simp only [Q, hθ]
    exact exists_smul_infinityVector hΓ γ (θ y)
  have key := hw.sum_smul_eq_zero (f := fun a => prismValue (fun u => G (F u)) (P ∘ a) (Q ∘ a))
    (fun γ a => by
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;>
        refine congrArg G (hF γ _ _ fun i => ?_) <;> fin_cases i
      exacts [hP γ _, hQ γ _, hQ γ _, hQ γ _, hP γ _, hP γ _, hQ γ _, hQ γ _, hP γ _, hP γ _,
        hP γ _, hQ γ _])
    fun a ha => by
      obtain ⟨p, hp⟩ := (h.ballSystem hΓ).exists_subset_ball_of_comp (projMap S)
        (fun x y => S.proj_eq_iff_exists_apply_eq.trans
          ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩, e ▸ γ.symm_apply_apply y⟩,
            fun ⟨γ, e⟩ => ⟨γ.1⁻¹, S.Γ.inv_mem γ.2, e ▸ γ.1.symm_apply_apply x⟩⟩)
        (τ := straightSimplex a) (by
          rintro _ ⟨t, rfl⟩
          exact not_not.1 (ha t))
      have hap : ∀ i, a i ∈ h.above hΓ 2 p := fun i =>
        straightPoint_vertex a i ▸ hp ⟨stdSimplex.vertex i, rfl⟩
      have hQp : ∀ i, Q (a i) = ⟨infinityVector p.1, infinityVector_mem_causal _⟩ := fun i =>
        Subtype.ext (congrArg infinityVector (hθ₀ p _ (hap i)))
      have h0 : ∀ (u : Fin 4 → {v : Space // v ∈ causal ∧ v ≠ 0}) {i j : Fin 4}, i ≠ j →
          u i = u j → F u = 0 := fun u i j hij e => funext fun q => by
        simp only [F, signedCount, AlternatingMap.map_eq_zero_of_eq spaceFrame.det
          (fun i => (u i).1) (congrArg Subtype.val e) hij, sign_zero]
        simp
      have h1 : F ![P (a 0), P (a 1), P (a 2), Q (a 2)] = 0 := funext fun q => by
        by_cases hq : S.proj q ∈ E
        · exact if_pos hq
        · have e : (fun i => ((![P (a 0), P (a 1), P (a 2), Q (a 2)] :
              Fin 4 → {v : Space // v ∈ causal ∧ v ≠ 0}) i).1) =
                ![ofPoint (a 0), ofPoint (a 1), ofPoint (a 2), infinityVector p.1] :=
            funext fun i => by
              fin_cases i
              exacts [rfl, rfl, rfl, congrArg Subtype.val (hQp 2)]
          have h1 : {γ : S.Γ | γ • q ∈ sector
              ![ofPoint (a 0), ofPoint (a 1), ofPoint (a 2), infinityVector p.1]} = ∅ :=
            Set.eq_empty_of_forall_notMem fun γ hγ => hq
              ⟨γ • q, Set.mem_iUnion.2 ⟨p, sector_subset_above hΓ h two_pos hap hγ⟩,
                S.proj_apply_of_mem γ.2 q⟩
          simp only [F, if_neg hq, signedCount, e, h1]
          simp
      show G (F ![P (a 0), Q (a 0), Q (a 1), Q (a 2)]) -
        G (F ![P (a 0), P (a 1), Q (a 1), Q (a 2)]) +
          G (F ![P (a 0), P (a 1), P (a 2), Q (a 2)]) = 0
      rw [h1, h0 _ (i := 1) (j := 2) (by decide) ((hQp 0).trans (hQp 1).symm),
        h0 _ (i := 2) (j := 3) (by decide) ((hQp 1).trans (hQp 2).symm)]
      simp
  have h2 : ∑ v ∈ T, w v • (G (F (Q ∘ v)) - G (F (P ∘ v))) = 0 := by
    have e := fun v : Fin 4 → UpperHalfSpace =>
      sub_eq_sum_prismValue (V := fun u => G (F u)) hV (P ∘ v) (Q ∘ v)
    rw [sum_congr rfl fun v _ => congrArg (w v • ·) (e v)]
    simp only [smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp only [smul_comm (w _) _ (prismValue _ _ _)]
    rw [← smul_sum]
    exact (congrArg _ (key i)).trans (smul_zero _)
  simp only [← map_sub, ← map_zsmul, ← map_sum] at h2
  filter_upwards [Filter.Germ.coe_eq.1 h2] with q hq hqE
  rw [← sub_eq_zero, ← sum_sub_distrib, ← hq, Finset.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, Pi.sub_apply, F, if_neg hqE, smul_eq_mul, mul_sub]
  rfl

end KashaevVolumeConjecture.RepresentationVolume
