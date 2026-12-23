import Canon.Lemmas.Links2.BordismFamily.StableCut
import Canon.Lemmas.Links2.IndexFiltration.Circle
import Canon.Lemmas.Links2.IndexFiltration.Cup
import Canon.Lemmas.Links2.IndexFiltration.Stage
import Canon.Published2.FramedFunction.Family.Sanity
import Canon.Published2.IndexFiltration.Noncritical
import Canon.Published2.IndexFiltration.Stage

/-!
# Tests of the stages of the index filtration

The function of a bordism is free.  On the circle each height that fits between the intervals is
one, with two frames at its maximum.  The disc, as a bordism from the empty set to its boundary,
belongs to the stage `0`, but not to the stages before.

A larger `k` allows more, and from the dimension on everything is allowed.  A bordism in which one
of the directions is degenerate has only one framed function.  For negative `k` the last time is a
framed function exactly on the bordisms on which it has no critical points.
-/

namespace Published2.IndexFiltration.StageSanity

open BordismFamily CategoryTheory FramedFunction HigherBord
open scoped ContDiff Topology

variable {n d : ℕ} {k k' : ℤ}

/-- A larger bound allows more, and from the dimension on the bound allows everything. -/
theorem exists_inclusion (hk : k ≤ k') : ∃ F : stage n d k ⟶ stage n d k',
    (∀ (m : HigherCat.SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (q : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len),
        ∃ q' : TypicalTuple n d k' m (fun i => (K.unop i).len) L.unop.len,
          ((F.app m).app K).app L q = q' ∧ q'.bordisms = q.bordisms ∧ q'.f = q.f ∧ q'.v = q.v) ∧
      (n ≤ k → IsIso F) := by
  let g {k k' : ℤ} (h : ∀ {r l : ℕ} {M : Set (Total r (d + 1) l)} {f : Total r (d + 1) l → ℝ}
      {v : Total r (d + 1) l → ℕ → (Fin r → ℝ) × (Fin (d + 1) → ℝ)},
      IsTypicalFamily n k M f v → IsTypicalFamily n k' M f v) : stage n d k ⟶ stage n d k' :=
    { app := fun m =>
        { app := fun K =>
            { app := fun L => TypeCat.ofHom fun q =>
                { bordisms := q.bordisms
                  f := q.f
                  v := q.v
                  support_f := q.support_f
                  support_v := q.support_v
                  isTypicalFamily := by
                    obtain ⟨r, M, w, hM, hw, hf⟩ := q.isTypicalFamily
                    exact ⟨r, M, w, hM, hw, h hf⟩
                  eq_last := q.eq_last
                  lt_a := q.lt_a
                  b_lt := q.b_lt } } } }
  refine ⟨g fun h => h.mono hk, fun m K L q => ⟨_, rfl, rfl, rfl, rfl⟩, fun hn => ?_⟩
  exact ⟨g fun h => (FamilySanity.isTypicalFamily_iff_of_le hn).2
    ((FamilySanity.isTypicalFamily_iff_of_le (hn.trans hk)).1 h), rfl, rfl⟩

/-- Framed functions may be forgotten.  A bordism in which one of the directions is degenerate has
exactly one of them. -/
theorem exists_forget : ∃ F : stage n d k ⟶ PBordGamma n (d + 1),
    (∀ (m : HigherCat.SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (q : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len),
        ((F.app m).app K).app L q = q.bordisms) ∧
      ∀ (m : HigherCat.SegalGamma) (K : (Fin (d + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
        (∃ i, (K.unop i).len = 0) → Function.Bijective (((F.app m).app K).app L) := by
  let F : stage n d k ⟶ PBordGamma n (d + 1) :=
    { app := fun m =>
        { app := fun K => { app := fun L => TypeCat.ofHom fun q => TypicalTuple.bordisms q } } }
  refine ⟨F, fun m K L q => rfl, fun m K L ⟨i, hi⟩ =>
    ⟨fun (q q' : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len) h => ?_, fun p => ?_⟩⟩
  · -- The function is the last time, and there are no vectors.
    have h1 (q : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len) :
        ∀ x ∈ total q.bordisms, q.f x = x.2.1 (Fin.last d) ∧ q.v x = 0 := by
      obtain ⟨r, σ, hI, hM⟩ := exists_simplex q.bordisms
      obtain ⟨w, hw, hf⟩ := q.exists_family hM σ.submersion
      have h2 : Set.EqOn (q.f ∘ Total.toInf) (fun x => x.2.1 (Fin.last d)) σ.M := fun x hx => by
        have h3 := (exists_last_ne_zero σ hi hx).1
        rw [hI] at h3
        exact q.eq_last _ (hM.subset ⟨x, hx, rfl⟩) i 0 h3.1 h3.2
      rintro _ hx'
      obtain ⟨x, hx, rfl⟩ := hM.superset hx'
      refine ⟨h2 hx, funext fun j => ?_⟩
      obtain ⟨c, hc⟩ := exists_isParametrization σ.submersion hx
      rw [hw x hx, hf.eq_zero hc]
      · exact Prod.ext (funext fun i => by simp [extendZero]) rfl
      · rw [(hc.inMember_eventuallyEq h2).fderiv_eq]
        exact (fderiv_last_ne_zero σ.submersion hc).2 (exists_last_ne_zero σ hi hx).2
    have h : q.bordisms = q'.bordisms := h
    exact TypicalTuple.ext_of_eqOn h
      (fun x hx => (h1 q x hx).1.trans (h1 q' x (h ▸ hx)).1.symm)
      fun x hx => (h1 q x hx).2.trans (h1 q' x (h ▸ hx)).2.symm
  · obtain ⟨r, σ, hI, hM⟩ := exists_simplex p
    obtain ⟨q, hq, -⟩ := TypicalTuple.exists_of_family (k := k) p hM
      (isTypicalFamily_last σ.submersion fun x hx => (exists_last_ne_zero σ hi hx).2)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ h => h) fun _ _ _ h => h
    exact ⟨q, hq⟩

/-- The structure maps keep the values of the function and the vectors. -/
theorem map_map_map {m m' : HigherCat.SegalGamma} {K K' : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    {L L' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (g : K ⟶ K') (e : L ⟶ L')
    (q : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len)
    (q' : TypicalTuple n d k m' (fun i => (K'.unop i).len) L'.unop.len)
    (h : (((stage n d k).obj m').obj K').map e
      ((((stage n d k).obj m').map g).app L ((((stage n d k).map φ).app K).app L q)) = q')
    (x : TotalInf (d + 1) L'.unop.len) (hx : x ∈ total q'.bordisms) :
    q'.f x = q.f (TotalInf.map e.unop.toOrderHom x) ∧
      q'.v x = q.v (TotalInf.map e.unop.toOrderHom x) := by
  subst h
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
  have h1 : TotalInf.map e.unop.toOrderHom x ∈ total ((q.gamma φ.hom.toFun).reindex
    fun i => (g.unop i).toOrderHom).bordisms := Set.mem_iUnion_of_mem β hβ
  have h2 : TotalInf.map e.unop.toOrderHom x ∈ total (q.gamma φ.hom.toFun).bordisms :=
    (isPart_reindex _ _).subset h1
  exact ⟨(Set.indicator_of_mem h1 _).trans (Set.indicator_of_mem h2 _),
    (Set.indicator_of_mem h1 _).trans (Set.indicator_of_mem h2 _)⟩

/-- For negative `k` the last time is a framed function on the bordisms on which it has no critical
points. -/
theorem mem_noncritical_iff (hk : k < 0) {m : ℕ} {K : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordGamma n (d + 1)).obj m).obj K).obj L) :
    p ∈ (noncritical n d m K).obj L ↔
      ∃ q : TypicalTuple n d k m (fun i => (K.unop i).len) L.unop.len,
        q.bordisms = p ∧ ∀ x ∈ total q.bordisms, q.f x = x.2.1 (Fin.last d) := by
  obtain ⟨r, σ, τ, hσ, hI, hM⟩ := exists_simplices p
  have hτ : Total.toInf '' τ.M = total p := by
    rw [hM, Set.image_iUnion]
    exact Set.iUnion_congr fun β => (hσ β).2.1
  have hp : p ∈ (noncritical n d m K).obj L ↔
      ∀ x ∈ τ.M, ∃ v ∈ verticalSpace τ.M x, v.2 (Fin.last d) ≠ 0 := by
    constructor
    · intro h x hx
      obtain ⟨β, hx⟩ := Set.mem_iUnion.1 (hM.subset hx)
      obtain ⟨r', σ', -, hM', h⟩ := h β
      obtain ⟨v, hv, hv1⟩ := (isRegularCut_congr (σ β) σ' ((hσ β).2.1.trans hM'.symm)).2 h x hx
        (fun _ => trivial) 1
      exact ⟨v, ((hσ β).2.2 x hx).symm ▸ hv, (hv1 ⟨_, rfl⟩).trans_ne one_ne_zero⟩
    · intro h β
      refine ⟨r, σ β, (hσ β).1, (hσ β).2.1, fun x hx _ t => ?_⟩
      obtain ⟨v, hv, hv0⟩ := h x (hM.superset (Set.mem_iUnion_of_mem β hx))
      refine ⟨(t ⟨_, rfl⟩ / v.2 (Fin.last d)) • v,
        Submodule.smul_mem _ _ ((hσ β).2.2 x hx ▸ hv), ?_⟩
      rintro ⟨_, rfl⟩
      exact div_mul_cancel₀ _ hv0
  rw [hp]
  constructor
  · intro h
    obtain ⟨q, hq, hf, -⟩ := TypicalTuple.exists_of_family (k := k) p hτ
      (isTypicalFamily_last τ.submersion h) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ h => h)
      fun _ _ _ h => h
    refine ⟨q, hq, fun x hx => ?_⟩
    rw [hq, ← hτ] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    exact hf x hx
  · rintro ⟨q, rfl, hf⟩ x hx
    obtain ⟨w, -, hw⟩ := q.exists_family hτ τ.submersion
    obtain ⟨c, hc⟩ := exists_isParametrization τ.submersion hx
    have h : Set.EqOn (q.f ∘ Total.toInf) (fun x => x.2.1 (Fin.last d)) τ.M :=
      fun x hx => hf _ (hτ.subset ⟨x, hx, rfl⟩)
    rw [← fderiv_last_ne_zero τ.submersion hc, ← (hc.inMember_eventuallyEq h).fderiv_eq]
    exact (((FamilySanity.isTypicalFamily_iff_of_neg hk).1 hw).2.2 x hx).2 c hc

/-- The disc of dimension one, as a bordism from the empty set to its boundary, has framed functions
with critical points of index `0`, and none without critical points. -/
theorem exists_cup_iff : (∃ q : TypicalTuple 1 0 k 1 (fun _ => 1) 0,
    q.bordisms = single PBordSimplex.cup) ↔ 0 ≤ k := by
  have hM : Total.toInf '' cupSet = total (single PBordSimplex.cup) :=
    (Set.iUnion_const (ι := Fin 1) _).symm
  constructor
  · rintro ⟨q, hq⟩
    by_contra hk
    have hI (i : Fin 1) : q.bordisms.1.1 i = cupIntervals := by rw [hq]; rfl
    have hM' := hM.trans (congrArg total hq).symm
    obtain ⟨w, -, hw⟩ := q.exists_family hM' PBordSimplex.cup.submersion
    obtain ⟨x, hx, h⟩ := exists_fderiv_cup_eq_zero hw.continuousOn_function
      (fun x hx h => by
        refine (q.eq_last _ (hM'.subset ⟨x, hx, rfl⟩) 0 1 ?_ ?_).trans h <;> rw [hI]
        · exact h.ge
        · exact h.trans_le (by norm_num))
      fun x hx h => by
        have h1 := q.lt_a _ (hM'.subset ⟨x, hx, rfl⟩) 1
        rw [hI] at h1
        exact h1 h
    exact (((FamilySanity.isTypicalFamily_iff_of_neg (not_le.1 hk)).1 hw).2.2 x hx).2 _
      (isParametrization_cupChart hx) h
  · intro hk
    obtain ⟨q, hq, -⟩ := TypicalTuple.exists_of_family _ hM (isTypicalFamily_cup hk)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ h => h) fun _ _ _ h => h
    exact ⟨q, hq⟩

/-- The heights of the circle.  The last time is the case `a = 0` and `b = 1`. -/
theorem encard_height (a b : ℝ) : {q : TypicalTuple 1 0 k 1 (fun _ => 1) 0 |
    q.bordisms = single PBordSimplex.circle ∧ ∀ x ∈ circleSet,
      q.f x.toInf = 1 / 2 + (a * x.1 0 + b * (x.2.1 0 - 1 / 2))}.encard =
        if 1 ≤ k ∧ 0 < a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 < 4 then 2 else 0 := by
  have hM : Total.toInf '' circleSet = total (single PBordSimplex.circle) :=
    (Set.iUnion_const (ι := Fin 1) _).symm
  have h1 {q : TypicalTuple 1 0 k 1 (fun _ => 1) 0} (hq : q.bordisms = single PBordSimplex.circle)
      (hf : ∀ x ∈ circleSet, q.f x.toInf = circleHeight a b x) :
      ∃ w : Total 1 1 0 → ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ),
        (∀ x ∈ circleSet, ∀ i, q.v x.toInf i = (extendZero 1 (w x i).1, (w x i).2)) ∧
          IsTypicalFamily 1 k circleSet (circleHeight a b) w := by
    obtain ⟨w, hw, h⟩ := q.exists_family (hM.trans (congrArg total hq).symm) isSubmersed_circleSet
    exact ⟨w, hw, h.congr hf fun _ _ => rfl⟩
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · rw [if_neg fun h => h.2.1.ne' hab, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun q ⟨hq, hf⟩ => ?_
    obtain ⟨w, -, hw⟩ := h1 hq hf
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    let x : Total 1 1 0 := (fun _ => 1 / 8, fun _ => 1 / 2, ExtSimplex.vertex 0)
    have hx : x ∈ circleSet := by
      change (1 / 8 : ℝ) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = 1 / 64
      norm_num
    simpa [ha, hb] using isTypicalPoint_circle_iff.1
      (hw.isTypicalPoint_of (isParametrization_circleRotation hx))
  obtain ⟨y, hy, hy0, hyA⟩ := exists_top hab
  have hN : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hy1 : 0 < a * y.1 0 + b * (y.2.1 0 - 1 / 2) := hyA ▸ by positivity
  -- The framed functions whose vector at the maximum is given by `s`.
  let V (s : ℝ) (x : Total 1 1 0) : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    if x = y then Pi.single 0 (s • circleTangent y) else 0
  let P (s : ℝ) (q : TypicalTuple 1 0 k 1 (fun _ => 1) 0) : Prop :=
    q.bordisms = single PBordSimplex.circle ∧ (∀ x ∈ circleSet, q.f x.toInf = circleHeight a b x) ∧
      ∀ x ∈ circleSet, ∀ i, q.v x.toInf i = (extendZero 1 (V s x i).1, (V s x i).2)
  have h2 {q : TypicalTuple 1 0 k 1 (fun _ => 1) 0} (hq : q.bordisms = single PBordSimplex.circle)
      (hf : ∀ x ∈ circleSet, q.f x.toInf = circleHeight a b x) : (1 ≤ k ∧ a ^ 2 + b ^ 2 < 4) ∧
      ∃ s : ℝ, s ^ 2 * (√(a ^ 2 + b ^ 2) / 8) = 2 ∧ P s q := by
    obtain ⟨w, hw, h⟩ := h1 hq hf
    obtain ⟨hk, s, hs, hws⟩ := (isTypicalFamily_circle_iff hy hy0 hy1).1 h
    refine ⟨⟨hk, ?_⟩, s, hyA ▸ hs, hq, hf, fun x hx i => by rw [hw x hx, hws x hx]⟩
    have h3 := q.lt_a y.toInf ((hM.trans (congrArg total hq).symm).subset ⟨y, hy, rfl⟩) 1
    rw [hf y hy, circleHeight, hyA, hq] at h3
    have h4 : 1 / 2 + √(a ^ 2 + b ^ 2) / 8 < 3 / 4 :=
      h3 ((circleSet_height hy).2.trans_lt (by norm_num : (5 : ℝ) / 8 < 3 / 4))
    exact ((Real.sqrt_lt' two_pos).1 (by linarith)).trans_eq (by norm_num)
  have h3 {s : ℝ} {q q' : TypicalTuple 1 0 k 1 (fun _ => 1) 0} (hq : P s q) (hq' : P s q') :
      q = q' := by
    refine TypicalTuple.ext_of_eqOn (hq.1.trans hq'.1.symm) ?_ ?_ <;> rw [hq.1, ← hM] <;>
      rintro _ ⟨x, hx, rfl⟩
    · rw [hq.2.1 x hx, hq'.2.1 x hx]
    · exact funext fun i => by rw [hq.2.2 x hx, hq'.2.2 x hx]
  have h4 (hk : 1 ≤ k ∧ a ^ 2 + b ^ 2 < 4) {s : ℝ} (hs : s ^ 2 * (√(a ^ 2 + b ^ 2) / 8) = 2) :
      ∃ q, P s q := by
    have h5 (x : Total 1 1 0) (hx : x ∈ circleSet) :
        1 / 4 < circleHeight a b x ∧ circleHeight a b x < 3 / 4 := by
      have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
      obtain ⟨h5, h6⟩ := abs_lt_of_sq_lt_sq' (a := a * x.1 0 + b * (x.2.1 0 - 1 / 2)) (b := 1 / 4)
        (by nlinarith [sq_nonneg (b * x.1 0 - a * (x.2.1 0 - 1 / 2))]) (by norm_num)
      unfold circleHeight
      constructor <;> linarith
    refine TypicalTuple.exists_of_family _ hM ((isTypicalFamily_circle_iff hy hy0 hy1).2
      ⟨hk.1, s, hyA ▸ hs, fun _ _ => rfl⟩) (fun x hx i j h6 h7 => ?_) (fun x hx j h6 => ?_)
        fun x hx j h6 => ?_ <;> obtain ⟨h8, h9⟩ := circleSet_height hx
    · rw [Fin.fin_one_eq_zero i] at h6 h7
      fin_cases j
      · linarith [show x.2.1 0 ≤ 1 / 4 from h7]
      · linarith [show 3 / 4 ≤ x.2.1 0 from h6]
    · fin_cases j
      · linarith [show x.2.1 0 < 0 from h6]
      · exact (h5 x hx).2
    · fin_cases j
      · exact (h5 x hx).1
      · linarith [show 1 < x.2.1 0 from h6]
  split_ifs with h
  · -- There are two solutions `s`.
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 * (√(a ^ 2 + b ^ 2) / 8) = 2 := by
      refine ⟨4 / √√(a ^ 2 + b ^ 2), by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt hN.le]
      field_simp
      norm_num
    obtain ⟨q, hq⟩ := h4 ⟨h.1, h.2.2⟩ hs
    obtain ⟨q', hq'⟩ := h4 ⟨h.1, h.2.2⟩ (s := -s) (by rwa [neg_sq])
    refine Eq.trans (congrArg Set.encard (Set.ext fun p => ⟨fun hp => ?_, ?_⟩))
      (Set.encard_pair (x := q) (y := q') ?_)
    · obtain ⟨-, t, ht, hp⟩ := h2 hp.1 hp.2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ (by positivity) (ht.trans hs.symm))
        with rfl | rfl
      · exact .inl (h3 hp hq)
      · exact .inr (h3 hp hq')
    · rintro (rfl | rfl)
      · exact ⟨hq.1, hq.2.1⟩
      · exact ⟨hq'.1, hq'.2.1⟩
    · rintro rfl
      have h5 := (hq.2.2 y hy 0).symm.trans (hq'.2.2 y hy 0)
      simp only [V, if_true, Pi.single_eq_same] at h5
      have h6 : s * -(y.2.1 0 - 1 / 2) = -s * -(y.2.1 0 - 1 / 2) :=
        congrFun (extendZero_injective 1 (congrArg Prod.fst h5)) 0
      have h7 : s * y.1 0 = -s * y.1 0 := congrFun (congrArg Prod.snd h5) 0
      have h8 : y.2.1 0 - 1 / 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hs0
      have h9 : y.1 0 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hs0
      rw [h8, h9, mul_zero, mul_zero, add_zero] at hy1
      exact hy1.false
  · refine Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun q ⟨hq, hf⟩ => h ?_)
    have h5 := (h2 hq hf).1
    exact ⟨h5.1, by positivity, h5.2⟩

end Published2.IndexFiltration.StageSanity
