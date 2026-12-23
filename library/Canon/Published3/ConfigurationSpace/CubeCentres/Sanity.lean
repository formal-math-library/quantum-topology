import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.Centres
import Canon.Published3.ConfigurationSpace.CubeCentres
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for the centres of little cubes

The centre of a box of an embedding is the constant term of the map of the box. The identity of the
cube has the centre `0`, the centres of a composite are the images of the centres of the embeddings
put in the boxes, and permuting the boxes permutes the centres. For a finite set `I` the map of
centres is a homotopy equivalence, and every configuration is in its image; for `k ≥ 1` it is not
injective.
-/

namespace Published3.cubeCentres

open Operad

variable {k : ℕ} {I : Type*}

/-- The centre of a box is the image of the origin. -/
theorem coe_apply_eq (c : {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}) (i : I) :
    ((cubeCentres k I c).1 i : Fin k → ℝ) = rectilinearMap (c.1 i) 0 :=
  rfl

/-- The centre of the box with the coefficients `(a, b)` is `b`. -/
theorem coe_apply (c : {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}) (i : I) :
    ((cubeCentres k I c).1 i : Fin k → ℝ) = (c.1 i).2 :=
  (coe_apply_eq c i).trans (funext fun j => by simp [rectilinearMap])

/-- The centre of the identity of the cube is `0`. -/
theorem coe_one (k : ℕ) (i : Fin 1) :
    ((cubeCentres k (Fin 1) (rectilinearLittleCubes k).one).1 i : Fin k → ℝ) = 0 :=
  coe_apply _ i

/-- The centres of a composite of operations are the images of the centres. -/
theorem coe_comp {n : ℕ} (js : Fin n → ℕ) (c : (rectilinearLittleCubes k).ops n)
    (d : ∀ i, (rectilinearLittleCubes k).ops (js i)) (i : Fin n) (j : Fin (js i)) :
    ((cubeCentres k _ ((rectilinearLittleCubes k).comp js c d)).1 (finSigmaFinEquiv ⟨i, j⟩) :
      Fin k → ℝ) = rectilinearMap (c.1 i) ((cubeCentres k _ (d i)).1 j) := by
  refine (coe_apply _ _).trans (.trans ?_ (congrArg _ (coe_apply (d i) j).symm))
  change (rectilinearComp (c.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1)
    ((d _).1 (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2)).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Permuting the boxes permutes their centres. -/
theorem relabel_apply {n m : ℕ} (e : Fin n ≃ Fin m) (c : (rectilinearLittleCubes k).ops n)
    (i : Fin n) : (cubeCentres k (Fin m) ((rectilinearLittleCubes k).relabel e c)).1 (e i) =
      (cubeCentres k (Fin n) c).1 i := by
  refine Subtype.ext ((coe_apply _ _).trans (.trans ?_ (coe_apply _ _).symm))
  change (c.1 (e.symm (e i))).2 = _
  rw [e.symm_apply_apply]

/-- For `k ≥ 1` an embedding is not determined by its centres: the identity of the cube and the
contraction to half the size both have the centre `0`. -/
theorem not_injective (k : ℕ) : ¬ Function.Injective (cubeCentres (k + 1) (Fin 1)) := fun h => by
  have hc := FoundationalLemmas.RectilinearCubes.isRectEmbedding_of_separated (k := k + 1)
    (S := Fin 1) (a := 1 / 2) (b := fun _ => 0) (by norm_num) (fun _ _ => by norm_num)
    fun s t hst => (hst (Subsingleton.elim s t)).elim
  have h' := congrArg Subtype.val (@h ⟨_, hc⟩ (rectilinearLittleCubes (k + 1)).one
    (Subtype.ext (funext fun i => Subtype.ext ((coe_apply _ i).trans (coe_one _ i).symm))))
  have h₂ : (1 / 2 : ℝ) = 1 := congrFun (congrArg Prod.fst (congrFun h' 0)) 0
  norm_num at h₂

/-! ### The map of centres is a homotopy equivalence -/

/-- Boxes with the same centres and smaller sides are again disjoint boxes in the cube. -/
theorem isRectEmbedding_of_le {c d : I → (Fin k → ℝ) × (Fin k → ℝ)} (hc : IsRectEmbedding c)
    (hb : ∀ i, (d i).2 = (c i).2) (hpos : ∀ i j, 0 < (d i).1 j)
    (hle : ∀ i j, (d i).1 j ≤ (c i).1 j) : IsRectEmbedding d := by
  have key : ∀ i, ∀ x ∈ openCube k, ∃ y ∈ openCube k,
      rectilinearMap (c i) y = rectilinearMap (d i) x := fun i x hx => by
    refine ⟨fun j => (d i).1 j / (c i).1 j * x j, Set.mem_univ_pi.2 fun j => abs_lt.1 ?_,
      funext fun j => ?_⟩
    · have hx' := abs_lt.2 (Set.mem_univ_pi.1 hx j)
      rw [abs_mul, abs_of_pos (div_pos (hpos i j) (hc.1 i j))]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (hc.1 i j)).2 (hle i j))).trans_lt hx'
    · have := (hc.1 i j).ne'
      simp only [rectilinearMap, hb]
      field_simp
  refine ⟨hpos, fun i x hx => ?_, fun i i' hii' => Set.disjoint_left.2 ?_⟩
  · obtain ⟨y, hy, h⟩ := key i x hx
    exact h ▸ hc.2.1 i hy
  · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h'⟩
    obtain ⟨y, hy, h⟩ := key i x hx
    obtain ⟨y', hy', h''⟩ := key i' x' hx'
    exact Set.disjoint_left.1 (hc.2.2 hii') ⟨y, hy, h⟩ ⟨y', hy', h''.trans h'⟩

/-- Two families of embeddings with the same centres are homotopic when the boxes of the second are
smaller. -/
theorem homotopic_of_le {X : Type*} [TopologicalSpace X]
    (f g : C(X, {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}))
    (hb : ∀ x i, ((g x).1 i).2 = ((f x).1 i).2)
    (hle : ∀ x i j, ((g x).1 i).1 j ≤ ((f x).1 i).1 j) : f.Homotopic g := by
  have hf : ∀ i, Continuous fun p : unitInterval × X => (f p.2).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
  have hg : ∀ i, Continuous fun p : unitInterval × X => (g p.2).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (g.continuous.comp continuous_snd))
  refine ⟨⟨⟨fun p => ⟨fun i => (fun j => (1 - (p.1 : ℝ)) * ((f p.2).1 i).1 j +
    p.1 * ((g p.2).1 i).1 j, ((f p.2).1 i).2), ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine isRectEmbedding_of_le (f p.2).2 (fun _ => rfl) (fun i j => ?_) fun i j => ?_
    · have h₁ := (f p.2).2.1 i j
      have h₂ := (g p.2).2.1 i j
      nlinarith [p.1.2.1, p.1.2.2, hle p.2 i j]
    · nlinarith [p.1.2.1, p.1.2.2, hle p.2 i j]
  · refine .subtype_mk (continuous_pi fun i => .prodMk (continuous_pi fun j => ?_) (hf i).snd) _
    have h₁ := (continuous_apply j).comp (hf i).fst
    have h₂ := (continuous_apply j).comp (hg i).fst
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h₁).add
      ((continuous_subtype_val.comp continuous_fst).mul h₂)
  · exact Subtype.ext (funext fun i => Prod.ext (funext fun j => by simp) rfl)
  · exact Subtype.ext (funext fun i => Prod.ext (funext fun j => by simp) (hb x i).symm)

/-- There is a continuous positive side for disjoint cubes with given centres. -/
theorem exists_side (k : ℕ) (I : Type*) [Finite I] :
    ∃ g : C(TopCat.configurationSpace I (openCube k), ℝ), ∀ p, 0 < g p ∧
      (∀ i j, |(p.1 i : Fin k → ℝ) j| + g p ≤ 1) ∧
      ∀ i i', i ≠ i' → ∃ j, 2 * g p ≤ |(p.1 i : Fin k → ℝ) j - (p.1 i' : Fin k → ℝ) j| := by
  classical
  have := Fintype.ofFinite I
  let f : I × I → TopCat.configurationSpace I (openCube k) → ℝ := fun q p =>
    if q.1 = q.2 then 1 - ‖(p.1 q.1 : Fin k → ℝ)‖
    else ‖(p.1 q.1 : Fin k → ℝ) - (p.1 q.2 : Fin k → ℝ)‖ / 2
  have hp : ∀ i, Continuous fun p : TopCat.configurationSpace I (openCube k) =>
      (p.1 i : Fin k → ℝ) := fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  have hf : ∀ q, Continuous (f q) := fun q => by
    by_cases h : q.1 = q.2
    · simp only [f, if_pos h]
      exact continuous_const.sub (hp q.1).norm
    · simp only [f, if_neg h]
      exact ((hp q.1).sub (hp q.2)).norm.div_const 2
  have hlt : ∀ (p : TopCat.configurationSpace I (openCube k)) i,
      ‖(p.1 i : Fin k → ℝ)‖ < 1 := fun p i =>
    (pi_norm_lt_iff one_pos).2 fun j => abs_lt.2 (Set.mem_univ_pi.1 (p.1 i).2 j)
  have hpos : ∀ q p, 0 < f q p := fun q p => by
    by_cases h : q.1 = q.2
    · simpa only [f, if_pos h] using sub_pos.2 (hlt p q.1)
    · simpa only [f, if_neg h] using
        half_pos (norm_pos_iff.2 (sub_ne_zero.2 fun e => h (p.2 (Subtype.ext e))))
  have hone : ∀ q p, f q p ≤ 1 := fun q p => by
    by_cases h : q.1 = q.2
    · simp only [f, if_pos h, sub_le_self_iff, norm_nonneg]
    · simp only [f, if_neg h]
      linarith [norm_sub_le (p.1 q.1 : Fin k → ℝ) (p.1 q.2), hlt p q.1, hlt p q.2]
  have hle : ∀ q p, ∏ r, f r p ≤ f q p := fun q p => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    exact mul_le_of_le_one_right (hpos q p).le
      (Finset.prod_le_one (fun r _ => (hpos r p).le) fun r _ => hone r p)
  refine ⟨⟨fun p => ∏ q, f q p, continuous_finsetProd _ fun q _ => hf q⟩, fun p =>
    ⟨Finset.prod_pos fun q _ => hpos q p, fun i j => ?_, fun i i' hii' => ?_⟩⟩
  · have h := hle (i, i) p
    simp only [f, if_true] at h
    have := norm_le_pi_norm (p.1 i : Fin k → ℝ) j
    rw [Real.norm_eq_abs] at this
    change _ + ∏ q, f q p ≤ 1
    simp only [f]
    linarith
  · by_contra! h
    have h' := (pi_norm_lt_iff (x := (p.1 i : Fin k → ℝ) - (p.1 i' : Fin k → ℝ))
      (mul_pos two_pos (Finset.prod_pos fun q _ => hpos q p))).2 h
    have h'' := hle (i, i') p
    simp only [f, if_neg hii'] at h' h''
    linarith

/-- For a finite set `I` the map of centres is a homotopy equivalence. -/
theorem exists_homotopyEquiv (k : ℕ) (I : Type*) [Finite I] :
    ∃ e : ContinuousMap.HomotopyEquiv {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}
      (TopCat.configurationSpace I (openCube k)), e.toFun = cubeCentres k I := by
  obtain ⟨g, hg⟩ := exists_side k I
  let s : C(TopCat.configurationSpace I (openCube k),
      {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}) :=
    ⟨fun p => ⟨fun i => (fun _ => g p, p.1 i),
      FoundationalLemmas.RectilinearCubes.isRectEmbedding_of_separated (hg p).1 (hg p).2.1
        (hg p).2.2⟩, .subtype_mk (continuous_pi fun i => .prodMk
        (continuous_pi fun _ => g.continuous)
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))) _⟩
  let m : C({c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c},
      {c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c}) :=
    ⟨fun c => ⟨fun i => (fun j => min ((c.1 i).1 j) (g (cubeCentres k I c)), (c.1 i).2),
      isRectEmbedding_of_le c.2 (fun _ => rfl)
        (fun i j => lt_min (c.2.1 i j) (hg _).1) fun _ _ => min_le_left _ _⟩,
      .subtype_mk (continuous_pi fun i => by
        have h := (continuous_apply i).comp (continuous_subtype_val (p := IsRectEmbedding (k := k)))
        exact .prodMk (continuous_pi fun j => ((continuous_apply j).comp h.fst).min
          (g.continuous.comp (cubeCentres k I).continuous)) h.snd) _⟩
  refine ⟨⟨cubeCentres k I, s, ?_, ?_⟩, rfl⟩
  · exact (homotopic_of_le _ m (fun c i => (coe_apply c i).symm)
      fun c i j => min_le_right _ _).trans
      (homotopic_of_le (.id _) m (fun _ _ => rfl) fun c i j => min_le_left _ _).symm
  · have : (cubeCentres k I).comp s = .id _ :=
      ContinuousMap.ext fun p => Subtype.ext (funext fun i => Subtype.ext (coe_apply (s p) i))
    exact this ▸ .refl _

/-- Every configuration of finitely many points is the family of the centres of an embedding. -/
theorem surjective (k : ℕ) (I : Type*) [Finite I] : Function.Surjective (cubeCentres k I) := by
  obtain ⟨g, hg⟩ := exists_side k I
  exact fun p => ⟨⟨fun i => (fun _ => g p, p.1 i),
    FoundationalLemmas.RectilinearCubes.isRectEmbedding_of_separated (hg p).1 (hg p).2.1 (hg p).2.2⟩,
    Subtype.ext (funext fun i => Subtype.ext (coe_apply _ i))⟩

end Published3.cubeCentres
