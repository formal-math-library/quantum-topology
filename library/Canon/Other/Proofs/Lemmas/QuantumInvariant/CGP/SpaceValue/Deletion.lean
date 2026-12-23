import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyDeletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Additive
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ClassErase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComponentSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyLift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion

/-!
# Deleting loops of degree zero

Loops coloured by modules of degree zero bear no condition on the class on the complement of a
graph. Where their colours are weighted by the deletion weights of the values of the class on
them, they may be deleted for the factor `Δ₊ Δ₋` each.

## Main results

* `Canon.SpaceRibbonGraph.exists_class_withLoops_of_weightDegree_zero`
* `Canon.SpaceRibbonGraph.valueWithLoops_deletion`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace SpaceRibbonGraph

/-- A compatible class on the complement of a graph is one beside added loops of degree zero. -/
theorem exists_class_withLoops_of_weightDegree_zero (R : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image R.1.image)
    (hc : ∀ j, weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (c j)) :
    ∃ θ', ((R.withLoops L c hd).sphereTriple θ').IsCompatible ∧
      ∀ (γ : C(Circle, ↥(R.withLoops L c hd).inSphere.imageᶜ))
        (γ' : C(Circle, ↥R.inSphere.imageᶜ)), (∀ w, (γ' w : SphereThree) = γ w) →
        θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') := by
  let W := R.withLoops L c hd
  have hWimg : W.inSphere.image = toSphereThree '' L.image ∪ R.inSphere.image := by
    rw [show W.inSphere.image = toSphereThree '' W.1.image from EmbeddedRibbonGraph.image_map ..,
      show W.1.image = _ from image_withLoops c hd, image_union,
      show R.inSphere.image = toSphereThree '' R.1.image from EmbeddedRibbonGraph.image_map ..]
  let ι : C(↥W.inSphere.imageᶜ, ↥R.inSphere.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 (hWimg ▸ subset_union_right))
  refine ⟨θ.comp (singularHomologyMap 1 ι), fun s (γ : C(Circle, ↥W.inSphere.imageᶜ)) hγ => ?_,
    fun γ γ' h => ?_⟩
  · show weightDegree (θ (singularHomologyMap 1 ι (loopHomologyClass γ))) _
    rw [singularHomologyMap_loopHomologyClass]
    have hRimg : R.inSphere.image = toSphereThree '' R.1.image := EmbeddedRibbonGraph.image_map ..
    have hRW : R.inSphere.image ⊆ W.inSphere.image := hWimg ▸ subset_union_right
    have hm : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image (W.inSphere.curve s)
        (W.inSphere.domain s) γ := hγ
    rcases strand_withLoops_cases R L c hd s with ⟨j, k1, k2, k3⟩ | ⟨s₀, k1, k2, k3⟩
    · rw [hm.loopHomologyClass_eq_zero hRW (fun t _ h => ?_) ι fun _ => rfl, map_zero]
      · exact k3 ▸ hc j
      · rw [k1, hRimg, toSphereThree_injective.mem_set_image] at h
        exact Set.disjoint_left.1 hd ⟨_, mem_iUnion.2 ⟨j, mem_range_self _⟩, rfl⟩ h
    · have hcur : R.inSphere.curve s₀ = fun t => toSphereThree (R.1.curve s₀ t) :=
        funext fun t => by rcases s₀ with x | x <;> rfl
      have key := hm.restrict hRW (fun t ht => ?_) ι fun _ => rfl
      · rw [k1, k2, ← hcur] at key
        exact Eq.subst (motive := fun X => weightDegree (θ (loopHomologyClass (ι.comp γ))) X)
          k3.symm (hθ s₀ (ι.comp γ) key)
      · rw [k1, hRimg]
        rw [k2] at ht
        exact mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨s₀, t, ht, rfl⟩))
  · show θ (singularHomologyMap 1 ι (loopHomologyClass γ)) = _
    rw [singularHomologyMap_loopHomologyClass]
    exact congrArg (fun x => θ (loopHomologyClass x))
      (ContinuousMap.ext fun w => Subtype.ext (h w).symm)

omit [r.AtLeastTwo] in
private lemma qPow_mul_degree (hr : r ≠ 0) (k : ℤ) (α : ℂ) :
    qPow r (k * r * (α + r - 1)) =
      (-1 : ℂ) ^ (k * ((r : ℤ) - 1)) * Complex.exp (π * Complex.I * k * α) := by
  rw [qPow, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  field_simp [show (r : ℂ) ≠ 0 from Nat.cast_ne_zero.2 hr]
  push_cast
  ring

/-- The parameter `1 - r` moved by the line of weight `2 r` has the weights of `r + 1`. -/
private lemma weightDim_shift_eq (μ : ℂ) :
    (weightDim (highestWeightModule r ((r : ℂ) + 1)) μ : ℂ) =
      weightDim (highestWeightModule r (1 - (r : ℂ)) ⊗ lineModule r 2) μ := by
  simp only [weightDim_tensor_lineModule, weightDim_highestWeightModule]
  refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  simp only [UnrolledQuantumGroup.hwWeight]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- A knot off a graph is a loop in the complement in the sphere. -/
lemma exists_core_loop (R : SpaceRibbonGraph r) (L : SpatialFramedLink)
    (i : Fin L.numComponents) (h : ∀ t, L.curve i t ∉ R.1.image) :
    ∃ γ : C(Circle, ↥R.inSphere.imageᶜ),
      ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (L.curve i t) := by
  let f : ℝ × ℂ → E3 := fun p => L.curve i p.1
  have hp : ∀ t z, f (t + 1, z) = f (t, z) := fun t _ => L.periodic i t
  refine ⟨⟨fun w => ⟨toSphereThree (Link.onSolidTorus f (w, 0)), fun hm => ?_⟩,
    ((continuous_toSphereThree.comp (Link.continuous_onSolidTorus hp
      ((L.smooth i).continuous.comp continuous_fst))).comp
        (Continuous.prodMk_left (0 : ℂ))).subtype_mk _⟩, fun t =>
    congrArg toSphereThree (Link.onSolidTorus_tubeCover hp (t, 0))⟩
  rw [show R.inSphere.image = toSphereThree '' R.1.image from EmbeddedRibbonGraph.image_map ..,
    toSphereThree_injective.mem_set_image] at hm
  exact h _ hm

/-- Loops coloured by the trivial line change nothing. -/
theorem value_withLoops_lineModule_zero (hr : ¬ 4 ∣ r) (R : SpaceRibbonGraph r)
    (hR : R.HasProjectiveStrand)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) :
    ∀ (K : SpatialFramedLink) (hd : Disjoint K.toFramedLink.image R.1.image),
      (R.withLoops K.toFramedLink (fun _ => lineModule r 0) hd).value = R.value := by
  suffices ∀ n, ∀ K : SpatialFramedLink, K.numComponents = n →
      ∀ hd : Disjoint K.toFramedLink.image R.1.image,
      (R.withLoops K.toFramedLink (fun _ => lineModule r 0) hd).value = R.value from
    fun K => this _ K rfl
  intro n
  induction n with
  | zero => exact fun K hn hd => value_withLoops_of_numComponents_eq_zero hn _ hd
  | succ n ih =>
    intro K hn hd
    obtain ⟨L', U, e, u, hU, hL', hb, he, -⟩ := K.exists_split_component ⟨0, by omega⟩
    obtain ⟨h', h₂⟩ := disjoint_withLoops_parts (G := R) (L := K.toFramedLink)
      (L' := L'.toFramedLink) (U := U.toFramedLink) e hb hd
    have h0 : weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (lineModule r 0) :=
      ModifiedStrand.weightDegree_lineModule_zero
    obtain ⟨θ', hθ', -⟩ :=
      exists_class_withLoops_of_weightDegree_zero R θ hθ _ _ h' fun _ => h0
    obtain ⟨γ, hγ⟩ := exists_core_loop (R.withLoops L'.toFramedLink (fun _ => lineModule r 0) h')
      U u fun t => Set.disjoint_left.1 (h₂ _)
        (by rw [U.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨u, t, rfl⟩)
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (θ' (loopHomologyClass γ))
    have hupd := value_withLoops_update e hb hU he (fun _ => lineModule r 0) (lineModule r 0) hd
      h' (h₂ _)
    replace hupd := (congrArg (fun c => (R.withLoops K.toFramedLink c hd).value)
      (Function.update_eq_self_iff.2 rfl)).symm.trans hupd
    rw [hupd, value_withLoops_lineModule _ (hasProjectiveStrand_withLoops hR _ _ h') θ' hθ' U hU _ u
      γ hγ z hz.symm hr 0
      (by simp), ih L' (by omega) h']
    simp

/-- A component of a link is a knot beside the others: coloured in degree zero these bear a
compatible class, with the given value on the component. -/
private lemma exists_component_class (R : SpaceRibbonGraph r) (hR : R.HasProjectiveStrand)
    (K : SpatialFramedLink) (hd : Disjoint K.toFramedLink.image R.1.image)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (α : Fin K.numComponents → ℂ)
    (hcore : ∀ i (γ : C(Circle, ↥R.inSphere.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (K.curve i t)) →
      θ (loopHomologyClass γ) = QuotientAddGroup.mk (α i))
    (i : Fin K.numComponents) (U : Fin K.numComponents → UnrolledWeightModule r) :
    ∃ (R' : SpaceRibbonGraph r) (U₁ : SpatialFramedLink) (u : Fin U₁.numComponents)
      (h₁ : Disjoint U₁.toFramedLink.image R'.1.image), U₁.numComponents = 1 ∧
      R'.HasProjectiveStrand ∧
      (∀ W, (R.withLoops K.toFramedLink (Function.update U i W) hd).value =
        (R'.withLoops U₁.toFramedLink (fun _ => W) h₁).value) ∧
      ((∀ j, weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (U j)) →
        ∃ (θ' : singularHomology 1 ↥R'.inSphere.imageᶜ →+
            ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (γ : C(Circle, ↥R'.inSphere.imageᶜ)),
          (R'.sphereTriple θ').IsCompatible ∧
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
            toSphereThree (U₁.curve u t)) ∧
          θ' (loopHomologyClass γ) = QuotientAddGroup.mk (α i)) := by
  obtain ⟨L', U₁, e, u, hU₁, -, hb, he, hcurve, -⟩ := K.exists_split_component i
  obtain ⟨h', h₂⟩ := disjoint_withLoops_parts (G := R) (L := K.toFramedLink)
    (L' := L'.toFramedLink) (U := U₁.toFramedLink) e hb hd
  let R' := R.withLoops L'.toFramedLink (fun k => U (e.symm (.inl k))) h'
  refine ⟨R', U₁, u, h₂ _, hU₁, hasProjectiveStrand_withLoops hR _ _ h',
    fun W => value_withLoops_update (G := R) (L := K.toFramedLink) (L' := L'.toFramedLink)
      (U := U₁.toFramedLink) e hb hU₁ he U W hd h' (h₂ _), fun hU => ?_⟩
  obtain ⟨θ', hθ', hloop⟩ := exists_class_withLoops_of_weightDegree_zero R θ hθ _ _ h'
    fun k => hU (e.symm (.inl k))
  obtain ⟨γ, hγ⟩ := exists_core_loop R' U₁ u fun t => Set.disjoint_left.1 (h₂ _)
    (by rw [U₁.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨u, t, rfl⟩)
  obtain ⟨γ', hγ'⟩ := exists_core_loop R K i fun t => Set.disjoint_left.1 hd
    (by rw [K.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨θ', γ, hθ', hγ, (hloop γ γ' fun w => ?_).trans (hcore i γ' hγ')⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
    ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  rw [hγ', hγ, hcurve]

/-- The loop of parameter `r + 1` is the one of parameter `1 - r` times the square of the phase
of the value `α` of the class on it. -/
lemma value_withLoops_lowest_shift {R' : SpaceRibbonGraph r} {U₁ : SpatialFramedLink}
    (hU₁ : U₁.numComponents = 1) (hR' : R'.HasProjectiveStrand)
    (h₁ : Disjoint U₁.toFramedLink.image R'.1.image)
    (θ' : singularHomology 1 ↥R'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ' : (R'.sphereTriple θ').IsCompatible) (u : Fin U₁.numComponents)
    (γ : C(Circle, ↥R'.inSphere.imageᶜ))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U₁.curve u t))
    {α : ℂ} (hz : θ' (loopHomologyClass γ) = QuotientAddGroup.mk α) :
    (R'.withLoops U₁.toFramedLink (fun _ => highestWeightModule r ((r : ℂ) + 1)) h₁).value =
      qPow r (-(((-1 : ℤ) : ℂ) * 2 * r * (α + r - 1))) *
        (R'.withLoops U₁.toFramedLink (fun _ => highestWeightModule r (1 - (r : ℂ))) h₁).value := by
  have hV : weightDegree (QuotientAddGroup.mk (0 : ℂ)) (highestWeightModule r (1 - (r : ℂ))) :=
    weightDegree_highestWeightModule_iff.2 (congrArg _ (by ring))
  have h := R'.sum_mul_value_withLoops_eq_zero _ h₁ hR' hU₁
    ![highestWeightModule r ((r : ℂ) + 1), highestWeightModule r (1 - (r : ℂ)) ⊗ lineModule r 2]
    ![1, -1] fun μ => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
        weightDim_shift_eq μ, add_neg_cancel]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero] at h
  have h2 := value_withLoops_tensor_lineModule R' θ' hθ' U₁ hU₁ h₁ u _ 0 α hV γ hγ hz
    (hasProjectiveStrand_withLoops hR' _ _ h₁) 1
  rw [mul_one] at h2
  rw [h, h2, show -(((-1 : ℤ) : ℂ) * 2 * r * (α + r - 1)) =
      ((2 : ℤ) : ℂ) * r * (α + r - 1) by push_cast; ring, qPow_mul_degree (NeZero.ne r),
    Even.neg_one_zpow (even_two.mul_right _)]
  congr 1
  rw [one_mul]
  congr 1
  push_cast
  ring

/-- The loops `K`, coloured in degree zero and weighted by the deletion weights of the values of
the class on them, are deleted for a factor `Δ₊ Δ₋` each. -/
theorem valueWithLoops_deletion (hr : ¬ 4 ∣ r) (R : SpaceRibbonGraph r)
    (hR : R.HasProjectiveStrand) (K : SpatialFramedLink)
    (hd : Disjoint K.toFramedLink.image R.1.image)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible)
    (α : Fin K.numComponents → ℂ) (hα : ∀ i (m : ℤ), α i ≠ m)
    (hcore : ∀ i (γ : C(Circle, ↥R.inSphere.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (K.curve i t)) →
      θ (loopHomologyClass γ) = QuotientAddGroup.mk (α i)) :
    ∑ j : Fin K.numComponents → Fin r,
        (∏ i, deletionWeight r (α i) (-((r : ℂ) - 1 - 2 * (j i : ℕ)))) *
          (R.withLoops K.toFramedLink
            (fun i => highestWeightModule r ((r : ℂ) - 1 - 2 * (j i : ℕ))) hd).value =
      (deltaPlus r * deltaMinus r) ^ K.numComponents * R.value := by
  let F : (Fin K.numComponents → UnrolledWeightModule r) → ℂ := fun c =>
    (R.withLoops K.toFramedLink c hd).value
  let P : UnrolledWeightModule r → Prop := weightDegree (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hcomp := exists_component_class R hR K hd θ hθ α hcore
  refine (Finset.sum_congr rfl fun j _ => congrArg (· * F _) (Finset.prod_congr rfl fun i _ =>
    congrArg (deletionWeight r (α i)) (show -((r : ℂ) - 1 - 2 * (j i : ℕ)) =
      ((-1 : ℤ) : ℂ) * ((r : ℂ) - 1 - 2 * (j i : ℕ)) by push_cast; ring))).trans
    ((sum_prod_deletionWeight_mul (F := F) (P := P) (t := fun _ => -1) hr ?_ ?_ hα
      (fun _ => .inr rfl) ?_ ?_ ?_ ?_).trans
        (congrArg _ (value_withLoops_lineModule_zero hr R hR θ hθ K hd)))
  · exact fun j => weightDegree_highestWeightModule_iff.2 (Eq.symm
      (QuotientAddGroup.eq_zero_iff _ |>.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨(r : ℤ) - 1 - (j : ℕ), by simp only [zsmul_eq_mul]; push_cast; ring⟩)))
  · exact ModifiedStrand.weightDegree_lineModule_zero
  · intro U i X Y e
    obtain ⟨R', U₁, u, h₁, -, hR', hF, -⟩ := hcomp i U
    exact (hF X).trans ((R'.value_withLoops_iso _ h₁ _ _ (fun _ => e)
      (hasProjectiveStrand_withLoops hR' _ _ h₁)).trans (hF Y).symm)
  · intro U i X p hp
    obtain ⟨R', U₁, u, h₁, hU₁, hR', hF, -⟩ := hcomp i U
    have h := R'.sum_mul_value_withLoops_eq_zero _ h₁ hR' hU₁
      ![X, subObject p hp, quotientObject p hp] ![1, -1, -1] fun μ => by
        simp [Fin.sum_univ_three, weightDim_add p hp μ]
    refine (hF X).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hF (subObject p hp))
      (hF (quotientObject p hp))).symm)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    linear_combination h
  · intro U i k hU hk
    obtain ⟨R', U₁, u, h₁, hU₁, hR', hF, hcl⟩ := hcomp i U
    obtain ⟨θ', γ, hθ', hγ, hz⟩ := hcl hU
    refine (hF _).trans (Eq.trans ?_ (congrArg _ (hF _)).symm)
    rw [value_withLoops_lineModule R' hR' θ' hθ' U₁ hU₁ h₁ u γ hγ _ hz hr k hk,
      value_withLoops_lineModule R' hR' θ' hθ' U₁ hU₁ h₁ u γ hγ _ hz hr 0 (by simp),
      show -(((-1 : ℤ) : ℂ) * k * r * (α i + r - 1)) = k * r * (α i + r - 1) by push_cast; ring,
      qPow_mul_degree (NeZero.ne r)]
    simp
  · intro U i hU
    obtain ⟨R', U₁, u, h₁, hU₁, hR', hF, hcl⟩ := hcomp i U
    obtain ⟨θ', γ, hθ', hγ, hz⟩ := hcl hU
    exact (hF _).trans ((value_withLoops_lowest_shift hU₁ hR' h₁ θ' hθ' u γ hγ hz).trans
      (congrArg _ (hF _)).symm)

end SpaceRibbonGraph

end Canon

end
