import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Homology of a product with the circle

`Hₙ₊₁(S¹ × X) ≅ Hₙ₊₁(X) × Hₙ(X)` for `n ≥ 1`, by the Mayer–Vietoris sequence of the cover by the
products of `X` with the circle minus one point. In particular `H₂(S¹ × S²)` and `H₂(S¹ × S¹)` are
infinite cyclic.
-/

noncomputable section

open Set Metric Complex

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

section DisjointUnion

variable {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
  (hdisj : Disjoint A B)

include hA hB hcover hdisj

/-- A class of a space split into two open pieces is a sum of classes of the pieces. -/
lemma exists_eq_add_of_disjoint (x : ReducedHomology X (n + 1)) :
    ∃ (u : ReducedHomology A (n + 1)) (v : ReducedHomology B (n + 1)),
      reducedMap (subtypeInclusion A) _ u + reducedMap (subtypeInclusion B) _ v = x := by
  have : IsEmpty ↥(A ∩ B) := by
    rw [hdisj.inter_eq]; infer_instance
  have hchains : ∀ k, Subsingleton (singularChains ↥(A ∩ B) k) := fun k ↦
    subsingleton_of_forall_eq 0 fun c ↦ DFunLike.congr_fun
      (singularChains_addHom_ext (f := AddMonoidHom.id _) (g := 0)
        fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) c
  refine exists_eq_add_of_connectingMap_eq_zero hA hB hcover ?_
  obtain ⟨z, hz⟩ := reducedClass_surjective (connectingMap hA hB hcover n x)
  rw [← hz, Subsingleton.elim z 0, map_zero]

/-- The two pieces of a disjoint open cover contribute independently. -/
lemma eq_zero_of_add_eq_zero_of_disjoint {u : ReducedHomology A n} {v : ReducedHomology B n}
    (h : reducedMap (subtypeInclusion A) _ u + reducedMap (subtypeInclusion B) _ v = 0) : u = 0 := by
  obtain ⟨a, rfl⟩ := reducedClass_surjective u
  obtain ⟨b, rfl⟩ := reducedClass_surjective v
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add] at h
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
  replace hw : singularBoundary X n w =
      pushChain (subtypeInclusion A) n a.1 + pushChain (subtypeInclusion B) n b.1 := hw
  obtain ⟨c, hc, hcw⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i A B)
    (bool_isOpen hA hB) (bool_cover hcover)
    (z := pushChain (subtypeInclusion A) n a.1 + pushChain (subtypeInclusion B) n b.1)
    (add_mem (chainsWithin_le_smallChains _ true (pushChain_mem (subtypeInclusion A) (fun x ↦ x.2) _))
      (chainsWithin_le_smallChains _ false (pushChain_mem (subtypeInclusion B) (fun x ↦ x.2) _))) hw
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hc
  rw [map_add] at hcw
  set d := pushChain (subtypeInclusion A) n a.1 - singularBoundary X n p with hd
  have hdA : d ∈ chainsWithin A n :=
    sub_mem (pushChain_mem (subtypeInclusion A) (fun x ↦ x.2) _) (singularBoundary_mem_chainsWithin hp)
  have hdB : d ∈ chainsWithin B n := by
    rw [show d = singularBoundary X n q - pushChain (subtypeInclusion B) n b.1 by
      rw [hd, sub_eq_sub_iff_add_eq_add, add_comm _ (singularBoundary X n p), hcw]]
    exact sub_mem (singularBoundary_mem_chainsWithin hq)
      (pushChain_mem (subtypeInclusion B) (fun x ↦ x.2) _)
  have hd0 : d = 0 := by
    have hle : chainsWithin (A ∩ B) n ≤ ⊥ := by
      rw [hdisj.inter_eq]
      exact chainsOf_le fun σ hσ ↦ absurd (hσ ⟨stdSimplex.vertex 0, rfl⟩) (notMem_empty _)
    exact (AddSubgroup.mem_bot).1 (hle (mem_chainsWithin_inter hdA hdB))
  obtain ⟨p', rfl⟩ := exists_pushChain_eq hp
  exact reducedClass_eq_zero.2
    ⟨p', (singularBoundary_pushChain_eq_iff p' a.1).1 (sub_eq_zero.1 hd0).symm⟩

end DisjointUnion

/-- The part of `S¹ × X` over a subset of the circle. -/
abbrev overArc (W : Set Circle) : Set (Circle × X) := Prod.fst ⁻¹' W

/-- The projection to `X` from the part over a subset of the circle. -/
def arcProjection (W : Set Circle) : C(↥(overArc (X := X) W), X) :=
  ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The copy of `X` at a point of a subset of the circle. -/
def arcSection {W : Set Circle} {c : Circle} (hc : c ∈ W) : C(X, ↥(overArc (X := X) W)) :=
  ⟨fun x ↦ ⟨(c, x), hc⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- The radial retraction to the circle. -/
def circleRetraction : C({v : ℂ // v ≠ 0}, Circle) :=
  ⟨fun v ↦ ⟨unitSphereRetraction ℂ v, (unitSphereRetraction ℂ v).2⟩,
    (continuous_subtype_val.comp (unitSphereRetraction ℂ).continuous).subtype_mk _⟩

lemma coe_circleRetraction (v : {v : ℂ // v ≠ 0}) :
    (circleRetraction v : ℂ) = ‖(v : ℂ)‖⁻¹ • (v : ℂ) := rfl

/-- A subset of the circle is convex towards `c` when every straight segment to `c` from one of its
points misses the origin and projects into it. -/
def IsArcConvex (W : Set Circle) (c : Circle) : Prop :=
  ∀ z ∈ W, ∀ t : unitInterval,
    ∃ h : (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (c : ℂ) ≠ 0, circleRetraction ⟨_, h⟩ ∈ W

lemma homotopic_arcSection {W : Set Circle} {c : Circle} (hW : IsArcConvex W c) (hc : c ∈ W) :
    (ContinuousMap.id (↥(overArc (X := X) W))).Homotopic
      ((arcSection hc).comp (arcProjection W)) :=
  have hval : Continuous fun q : unitInterval × ↥(overArc (X := X) W) ↦ (q.2 : Circle × X) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun q : unitInterval × ↥(overArc (X := X) W) ↦ (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous fun q : unitInterval × ↥(overArc (X := X) W) ↦
      ((q.2 : Circle × X).1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp hval)
  ⟨{ toFun := fun q : unitInterval × ↥(overArc (X := X) W) ↦
       ⟨(circleRetraction ⟨_, (hW _ q.2.2 q.1).fst⟩, q.2.1.2), (hW _ q.2.2 q.1).snd⟩
     continuous_toFun := Continuous.subtype_mk ((circleRetraction.continuous.comp
        (Continuous.subtype_mk (((continuous_const.sub ht).smul hz).add
          (ht.smul continuous_const)) _)).prodMk (continuous_snd.comp hval)) _
     map_zero_left := fun p ↦ by
      refine Subtype.ext (Prod.ext (Circle.coe_injective ?_) rfl)
      show ((circleRetraction _ : Circle) : ℂ) = _
      rw [coe_circleRetraction]
      simp [Circle.norm_coe]
     map_one_left := fun p ↦ by
      refine Subtype.ext (Prod.ext (Circle.coe_injective ?_) rfl)
      show ((circleRetraction _ : Circle) : ℂ) = _
      rw [coe_circleRetraction]
      simp [arcSection, Circle.norm_coe] }⟩

lemma reducedMap_arcSection {W : Set Circle} {c : Circle} (hW : IsArcConvex W c) (hc : c ∈ W)
    (u : ReducedHomology (↥(overArc (X := X) W)) n) :
    reducedMap (arcSection hc) n (reducedMap (arcProjection W) n u) = u := by
  rw [← reducedMap_comp, ← reducedMap_eq_of_homotopic (homotopic_arcSection hW hc), reducedMap_id]

lemma eq_of_antipodal {z c : Circle} {t : unitInterval}
    (h : (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (c : ℂ) = 0) : z = -c := by
  rw [add_eq_zero_iff_eq_neg] at h
  have hn := congrArg norm h
  rw [norm_neg, norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg t.2.1]
    at hn
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht] at h
  refine Circle.coe_injective ?_
  rw [Circle.coe_neg]
  have h2 : (1 / 2 : ℝ) • (z : ℂ) = (1 / 2 : ℝ) • (-(c : ℂ)) := by
    rw [smul_neg, ← h]; norm_num
  exact (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)) h2

lemma isArcConvex_compl_singleton (a : Circle) :
    IsArcConvex ({a}ᶜ : Set Circle) (-a) := by
  intro z hz t
  have hne : (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • ((-a : Circle) : ℂ) ≠ 0 := fun h ↦
    hz (Circle.coe_injective (by simpa using congrArg ((↑) : Circle → ℂ) (eq_of_antipodal h)))
  refine ⟨hne, fun h ↦ hz (Circle.coe_injective ?_)⟩
  have h1 := congrArg ((↑) : Circle → ℂ) (show circleRetraction ⟨_, hne⟩ = a from h)
  rw [coe_circleRetraction] at h1
  set v := (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • ((-a : Circle) : ℂ) with hv
  simp only at h1
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
  have h2 : v = ‖v‖ • (a : ℂ) := by
    rw [← h1, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun ht ↦ by
    have h3 : (-1 : ℝ) • (a : ℂ) = ‖v‖ • (a : ℂ) := by rw [← h2, hv, ht]; simp
    have := smul_left_injective ℝ (Circle.coe_ne_zero a) h3
    linarith
  have h4 : (1 - (t : ℝ)) • (z : ℂ) = (‖v‖ + t) • (a : ℂ) := by
    rw [add_smul, ← h2, hv, Circle.coe_neg, smul_neg, add_assoc, neg_add_cancel, add_zero]
  have h5 : ‖v‖ + t = 1 - t := by
    have := congrArg norm h4
    rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2),
      abs_of_nonneg (add_nonneg hpos.le t.2.1)] at this
    linarith
  rw [h5] at h4
  exact smul_right_injective ℂ (sub_pos.2 ht).ne' h4

lemma isArcConvex_upper {c : Circle} {s : ℝ} (hc : 0 < s * (c : ℂ).im) :
    IsArcConvex {z : Circle | 0 < s * (z : ℂ).im} c := by
  intro z hz t
  have him : 0 < s * ((1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (c : ℂ)).im := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    have h1 : 0 ≤ (1 - (t : ℝ)) * (s * (z : ℂ).im) := mul_nonneg (sub_nonneg.2 t.2.2) (le_of_lt hz)
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using hz
    · nlinarith [mul_pos h hc]
  have hne : (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • (c : ℂ) ≠ 0 := fun h ↦ by rw [h] at him; simp at him
  refine ⟨hne, ?_⟩
  show 0 < s * ((circleRetraction ⟨_, hne⟩ : Circle) : ℂ).im
  rw [coe_circleRetraction, Complex.smul_im, smul_eq_mul, mul_left_comm]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) him

/-- The projection `S¹ × X → X`. -/
def circleProjection (X : Type) [TopologicalSpace X] : C(Circle × X, X) := ContinuousMap.snd

/-- The copy `{1} × X` in `S¹ × X`. -/
def circleSlice (X : Type) [TopologicalSpace X] : C(X, Circle × X) :=
  ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩

lemma reducedMap_circleProjection_circleSlice (a : ReducedHomology X n) :
    reducedMap (circleProjection X) n (reducedMap (circleSlice X) n a) = a :=
  (reducedMap_comp _ _ a).symm.trans (reducedMap_id a)

lemma exists_circle_im_ne_zero : ∃ c : Circle, 0 < (c : ℂ).im :=
  ⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩, by simp⟩

lemma homotopic_circleSlice {c : Circle} :
    (circleSlice X).Homotopic ⟨fun x ↦ (c, x), continuous_const.prodMk continuous_id⟩ := by
  have : PathConnectedSpace Circle :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : Circle) c
  exact ⟨{ toFun := fun q ↦ (γ q.1, q.2)
           continuous_toFun := (γ.continuous.comp continuous_fst).prodMk continuous_snd
           map_zero_left := fun x ↦ Prod.ext γ.source rfl
           map_one_left := fun x ↦ Prod.ext γ.target rfl }⟩

/-- Reduced homology of a product with the circle. -/
theorem nonempty_reducedHomology_circleProd_equiv (n : ℕ) :
    Nonempty (ReducedHomology (Circle × X) (n + 2) ≃+
      ReducedHomology X (n + 2) × ReducedHomology X (n + 1)) := by
  let U : Set (Circle × X) := overArc {(1 : Circle)}ᶜ
  let V : Set (Circle × X) := overArc {(-1 : Circle)}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_fst
  have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_fst
  have hcover : U ∪ V = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    by_contra h
    simp only [U, V, mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, not_or, not_not]
      at h
    have := congrArg ((↑) : Circle → ℂ) (h.1.symm.trans h.2)
    norm_num at this
  have hcU : IsArcConvex ({(1 : Circle)}ᶜ) (-1) := isArcConvex_compl_singleton 1
  have hcV : IsArcConvex ({(-1 : Circle)}ᶜ) 1 := by
    simpa using isArcConvex_compl_singleton (-1 : Circle)
  have hmU : (-1 : Circle) ∈ ({(1 : Circle)}ᶜ : Set Circle) := fun h ↦ by
    have := congrArg ((↑) : Circle → ℂ) (mem_singleton_iff.1 h)
    norm_num at this
  have hmV : (1 : Circle) ∈ ({(-1 : Circle)}ᶜ : Set Circle) := fun h ↦ by
    have := congrArg ((↑) : Circle → ℂ) (mem_singleton_iff.1 h)
    norm_num at this
  -- the two halves of the intersection
  obtain ⟨c, hcpos⟩ := exists_circle_im_ne_zero
  let arc : ℝ → Set Circle := fun s ↦ {z : Circle | 0 < s * (z : ℂ).im}
  have harcpm : ∀ z : Circle, (z : ℂ).im ≠ 0 → z ≠ 1 ∧ z ≠ -1 := fun z hz ↦
    ⟨fun h ↦ hz (by simp [h]), fun h ↦ hz (by simp [h])⟩
  have hsub : ∀ s : ℝ, overArc (X := X) (arc s) ⊆ U ∩ V := fun s p hp ↦
    ⟨(harcpm p.1 fun h ↦ by simp [arc, h] at hp).1, (harcpm p.1 fun h ↦ by simp [arc, h] at hp).2⟩
  let piece : ℝ → Set ↥(U ∩ V) := fun s ↦ {p | p.1.1 ∈ arc s}
  let forget : ∀ s, C(piece s, ↥(overArc (X := X) (arc s))) := fun s ↦
    ⟨fun p : piece s ↦ ⟨p.1.1, p.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let back : ∀ s, C(↥(overArc (X := X) (arc s)), piece s) := fun s ↦
    ⟨fun p : ↥(overArc (X := X) (arc s)) ↦ ⟨⟨p.1, hsub s p.2⟩, p.2⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hpval : Continuous fun p : ↥(U ∩ V) ↦ (p : Circle × X) := continuous_subtype_val
  have hpopen : ∀ s, IsOpen (piece s) := fun s ↦
    isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_fst.comp hpval))))
  have hpcover : piece 1 ∪ piece (-1) = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    have him : (p.1.1 : ℂ).im ≠ 0 := by
      intro h
      have hn := Circle.norm_coe p.1.1
      have hre : (p.1.1 : ℂ) = ((p.1.1 : ℂ).re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hre, Complex.norm_real, Real.norm_eq_abs] at hn
      rcases eq_or_eq_neg_of_abs_eq hn with h1 | h1
      · exact p.2.1 (Circle.coe_injective (by rw [hre, h1]; simp))
      · exact p.2.2 (Circle.coe_injective (by rw [hre, h1]; simp))
    rcases him.lt_or_gt with h | h
    · exact Or.inr (show (0 : ℝ) < -1 * _ by linarith)
    · exact Or.inl (show (0 : ℝ) < 1 * _ by linarith)
  have hpdisj : Disjoint (piece 1) (piece (-1)) := Set.disjoint_left.2 fun p h h' ↦ by
    simp only [piece, arc, Set.mem_ofPred_eq] at h h'
    linarith
  have hc1 : c ∈ arc 1 := by simp only [arc, Set.mem_ofPred_eq]; linarith
  have hc2 : c⁻¹ ∈ arc (-1) := by
    simp only [arc, Set.mem_ofPred_eq, Circle.coe_inv_eq_conj, Complex.conj_im]
    linarith
  let sec : ∀ {s : ℝ} {d : Circle}, d ∈ arc s → C(X, ↥(U ∩ V)) := fun {s d} hd ↦
    ⟨fun x ↦ ⟨(d, x), hsub s (show (d, x) ∈ overArc (arc s) from hd)⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let proj : C(↥(U ∩ V), X) := ⟨fun p : ↥(U ∩ V) ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hproj : ∀ {s d} (hd : d ∈ arc s) {k} (a : ReducedHomology X k),
      reducedMap proj k (reducedMap (sec hd) k a) = a := fun hd k a ↦
    (reducedMap_comp _ _ a).symm.trans (reducedMap_id a)
  have hsurj : ∀ {s d} (hd : d ∈ arc s) (u : ReducedHomology (piece s) (n + 1)),
      reducedMap (subtypeInclusion (piece s)) _ u = reducedMap (sec hd) _
        (reducedMap (arcProjection (arc s)) _ (reducedMap (forget s) _ u)) := by
    intro s d hd u
    have h1 : reducedMap (back s) _ (reducedMap (forget s) _ u) = u :=
      (reducedMap_comp _ _ u).symm.trans (reducedMap_id u)
    conv_lhs => rw [← h1, ← reducedMap_arcSection (isArcConvex_upper hd) hd
      (reducedMap (forget s) _ u)]
    rw [← reducedMap_comp, ← reducedMap_comp]
    rfl
  let δ := connectingMap hU hV hcover (n + 1)
  let φ : ReducedHomology X (n + 1) →+ ReducedHomology ↥(U ∩ V) (n + 1) :=
    reducedMap (sec hc1) _ - reducedMap (sec hc2) _
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    let s1 : C(X, piece 1) := (back 1).comp (arcSection hc1)
    let s2 : C(X, piece (-1)) := (back (-1)).comp (arcSection hc2)
    have h := eq_zero_of_add_eq_zero_of_disjoint (hpopen 1) (hpopen (-1)) hpcover hpdisj
      (u := reducedMap s1 _ a) (v := -reducedMap s2 _ a) (by
        rw [map_neg, ← reducedMap_comp, ← reducedMap_comp, ← sub_eq_add_neg]
        exact ha)
    have h' := congrArg (reducedMap ((arcProjection (arc 1)).comp (forget 1)) _) h
    rwa [map_zero, ← reducedMap_comp, show ((arcProjection (arc 1)).comp (forget 1)).comp s1 =
      ContinuousMap.id X from rfl, reducedMap_id] at h'
  have hrange : ∀ y, y ∈ φ.range ↔ ∃ x, δ x = y := by
    intro y
    constructor
    · rintro ⟨a, rfl⟩
      refine exists_connectingMap_eq hU hV hcover ?_ ?_
      · rw [← reducedMap_arcSection hcU hmU (reducedMap
          (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) _ (φ a)),
          ← reducedMap_comp (arcProjection _)]
        show reducedMap (arcSection hmU) _ (reducedMap proj _ (φ a)) = _
        rw [AddMonoidHom.sub_apply, map_sub, hproj hc1, hproj hc2, sub_self, map_zero]
      · rw [← reducedMap_arcSection hcV hmV (reducedMap
          (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) _ (φ a)),
          ← reducedMap_comp (arcProjection _)]
        show reducedMap (arcSection hmV) _ (reducedMap proj _ (φ a)) = _
        rw [AddMonoidHom.sub_apply, map_sub, hproj hc1, hproj hc2, sub_self, map_zero]
    · rintro ⟨x, rfl⟩
      obtain ⟨u, v, huv⟩ :=
        exists_eq_add_of_disjoint (hpopen 1) (hpopen (-1)) hpcover hpdisj (δ x)
      set a := reducedMap (arcProjection (arc 1)) _ (reducedMap (forget 1) _ u)
      set b := reducedMap (arcProjection (arc (-1))) _ (reducedMap (forget (-1)) _ v)
      rw [hsurj hc1 u, hsurj hc2 v] at huv
      -- the image of `δ` dies in `U`
      have hker : reducedMap (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) _ (δ x) =
          (0 : ReducedHomology U (n + 1)) := by
        obtain ⟨z, rfl⟩ := reducedClass_surjective x
        obtain ⟨y, hy⟩ := exists_isConnectingPair hU hV hcover z
        rw [connectingMap_reducedClass hU hV hcover hy]
        obtain ⟨a', ha', _, _, _, hya⟩ := hy
        obtain ⟨a'', rfl⟩ := exists_pushChain_eq ha'
        refine reducedClass_eq_zero.2 ⟨a'', (singularBoundary_pushChain_eq_iff a'' _).1 ?_⟩
        rw [← hya]
        exact pushChain_comp (subtypeInclusion U) (ContinuousMap.inclusion inter_subset_left) y.1
      have hab : a + b = 0 := by
        have := congrArg (reducedMap (arcProjection ({(1 : Circle)}ᶜ)) (n + 1)) hker
        rw [map_zero, ← reducedMap_comp] at this
        change reducedMap proj (n + 1) (δ x) = 0 at this
        rwa [← huv, map_add, hproj hc1, hproj hc2] at this
      exact ⟨a, by
        rw [← huv]
        show φ a = reducedMap (sec hc1) _ a + reducedMap (sec hc2) _ b
        rw [eq_neg_of_add_eq_zero_right hab, map_neg, ← sub_eq_add_neg]
        rfl⟩
  let q : ReducedHomology (Circle × X) (n + 2) →+ φ.range :=
    δ.codRestrict _ fun x ↦ (hrange _).2 ⟨x, rfl⟩
  let Φ : ReducedHomology (Circle × X) (n + 2) →+
      ReducedHomology X (n + 2) × ReducedHomology X (n + 1) :=
    (reducedMap (circleProjection X) _).prod
      ((AddMonoidHom.ofInjective hφ).symm.toAddMonoidHom.comp q)
  have hslice : ∀ {W : Set Circle} {d : Circle} (hW : IsArcConvex W d) (hd : d ∈ W)
      (u : ReducedHomology (↥(overArc (X := X) W)) (n + 2)),
      reducedMap (subtypeInclusion (overArc (X := X) W)) _ u =
        reducedMap (circleSlice X) _ (reducedMap (arcProjection W) _ u) := by
    intro W d hW hd u
    conv_lhs => rw [← reducedMap_arcSection hW hd u]
    rw [← reducedMap_comp, reducedMap_eq_of_homotopic (f := circleSlice X)
      (homotopic_circleSlice (c := d))]
    rfl
  have hδslice : ∀ a, δ (reducedMap (circleSlice X) _ a) = 0 := by
    intro a
    obtain ⟨z, rfl⟩ := reducedClass_surjective a
    rw [reducedMap_reducedClass]
    refine (connectingMap_reducedClass hU hV hcover (y := 0)
      ⟨0, zero_mem _, pushChain (circleSlice X) (n + 2) z.1,
        pushChain_mem _ (fun x ↦ hmV) _, ⟨0, by simp [reducedCyclesMap]⟩, by simp⟩).trans ?_
    exact map_zero _
  refine ⟨AddEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun ab ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have hδ : δ x = 0 := by
      have h3 : q x = 0 := (AddMonoidHom.ofInjective hφ).symm.injective (by
        rw [map_zero]; exact h2)
      exact congrArg Subtype.val h3
    obtain ⟨u, v, huv⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover hδ
    rw [hslice hcU hmU u, hslice hcV hmV v, ← map_add] at huv
    rw [← huv] at h1 ⊢
    change reducedMap (circleProjection X) _ (reducedMap (circleSlice X) _ _) = 0 at h1
    rw [reducedMap_circleProjection_circleSlice] at h1
    rw [h1, map_zero]
  · obtain ⟨x₀, hx₀⟩ := (hrange _).1 (show φ ab.2 ∈ φ.range from ⟨ab.2, rfl⟩)
    refine ⟨x₀ + reducedMap (circleSlice X) _
      (ab.1 - reducedMap (circleProjection X) _ x₀), Prod.ext ?_ ?_⟩
    · show reducedMap (circleProjection X) _ _ = ab.1
      rw [map_add, reducedMap_circleProjection_circleSlice, add_sub_cancel]
    · show (AddMonoidHom.ofInjective hφ).symm (q _) = ab.2
      rw [AddEquiv.symm_apply_eq]
      refine Subtype.ext ?_
      show δ _ = φ ab.2
      rw [map_add, hδslice, add_zero, hx₀]

/-- Singular homology of a product with the circle. -/
theorem nonempty_singularHomology_circleProd_equiv (n : ℕ) :
    Nonempty (singularHomology (n + 2) (Circle × X) ≃+
      singularHomology (n + 2) X × singularHomology (n + 1) X) :=
  (nonempty_reducedHomology_circleProd_equiv (X := X) n).map fun e ↦
    (reducedHomologyEquiv _ (n + 1)).symm.trans
      (e.trans (AddEquiv.prodCongr (reducedHomologyEquiv X (n + 1)) (reducedHomologyEquiv X n)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `H₂(S¹ × S²)` is infinite cyclic. -/
theorem nonempty_singularHomology_two_circleProd_sphere (hE : Module.finrank ℝ E = 3) :
    Nonempty (singularHomology 2 (Circle × sphere (0 : E) 1) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_singularHomology_circleProd_equiv (X := sphere (0 : E) 1) 0
  obtain ⟨e₂⟩ := nonempty_singularHomology_sphere_equiv (E := E) (m := 1) hE
  have := subsingleton_singularHomology_sphere (E := E) (m := 2) hE one_ne_zero (by norm_num)
  have := uniqueOfSubsingleton (0 : singularHomology 1 (sphere (0 : E) 1))
  exact ⟨e.trans (AddEquiv.prodUnique.trans e₂)⟩

/-- The sphere `{1} × S²` carries `H₂(S¹ × S²)`. -/
theorem bijective_singularHomologyMap_circleSlice_sphere (hE : Module.finrank ℝ E = 3) :
    Function.Bijective (singularHomologyMap 2 (circleSlice (sphere (0 : E) 1))) := by
  obtain ⟨e⟩ := nonempty_singularHomology_two_circleProd_sphere (E := E) hE
  obtain ⟨e₂⟩ := nonempty_singularHomology_sphere_equiv (E := E) (m := 1) hE
  have hinv : Function.LeftInverse (singularHomologyMap 2 (circleProjection (sphere (0 : E) 1)))
      (singularHomologyMap 2 (circleSlice (sphere (0 : E) 1))) := fun a ↦
    (singularHomologyMap_comp _ _ a).symm.trans (singularHomologyMap_id a)
  let f : ℤ →+ ℤ := e₂.toAddMonoidHom.comp
    ((singularHomologyMap 2 (circleProjection _)).comp e.symm.toAddMonoidHom)
  have hf : Function.Surjective f :=
    e₂.surjective.comp (hinv.surjective.comp e.symm.surjective)
  have hf1 : f 1 ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := hf 1
    rw [show f k = k • f 1 by rw [← map_zsmul, smul_eq_mul, mul_one], h, smul_zero] at hk
    exact zero_ne_one hk
  have hinj : Function.Injective (singularHomologyMap 2 (circleProjection (sphere (0 : E) 1))) := by
    intro a b hab
    have h : f (e a) = f (e b) := by simp [f, hab]
    rw [show f (e a) = e a • f 1 by rw [← map_zsmul, smul_eq_mul, mul_one],
      show f (e b) = e b • f 1 by rw [← map_zsmul, smul_eq_mul, mul_one]] at h
    exact e.injective (smul_left_injective ℤ hf1 h)
  exact ⟨hinv.injective, fun a ↦ ⟨_, hinj (hinv _)⟩⟩

/-- `H₂` of the torus is infinite cyclic. -/
theorem nonempty_singularHomology_two_torus :
    Nonempty (singularHomology 2 (Circle × Circle) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_singularHomology_circleProd_equiv (X := Circle) 0
  have hE : Module.finrank ℝ ℂ = 0 + 2 := Complex.finrank_real_complex
  have h2 : Subsingleton (singularHomology 2 Circle) :=
    subsingleton_singularHomology_sphere (E := ℂ) (m := 1) hE two_ne_zero (by norm_num)
  obtain ⟨e₁⟩ : Nonempty (singularHomology 1 Circle ≃+ ℤ) :=
    nonempty_singularHomology_sphere_equiv (E := ℂ) (m := 0) hE
  have := uniqueOfSubsingleton (0 : singularHomology 2 Circle)
  exact ⟨e.trans (AddEquiv.uniqueProd.trans e₁)⟩

end Canon
