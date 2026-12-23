import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CubeSphere
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeBoxes
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Loops of a sphere and the chains of the cube

A loop of the sphere with collapsed cube, read as a chain modulo the chains missing the centre,
changes only by null chains under homotopy and turns concatenation into sums. So no positive
multiple of the loop of the identity is null-homotopic.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy

namespace Canon

namespace CubeLoop

open LinkHomology

variable {N : ℕ}

/-- A point of `ℝⁿ` moved to the nearest point of the cube. -/
def toUnitCube (N : ℕ) : C(Fin N → ℝ, Fin N → I) :=
  ⟨fun y i => projIcc (0 : ℝ) 1 zero_le_one (y i),
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)⟩

theorem coe_toUnitCube {y : Fin N → ℝ} (hy : y ∈ Icc (0 : Fin N → ℝ) 1) (i : Fin N) :
    (toUnitCube N y i : ℝ) = y i :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hy.1 i, hy.2 i⟩)

/-- A loop of a space continued constantly outside the cube. -/
def extend {X : Type} [TopologicalSpace X] {x : X} (f : Ω^ (Fin N) X x) : C(Fin N → ℝ, X) :=
  f.1.comp (toUnitCube N)

/-- The centre of the sphere with collapsed cube. -/
def centre (N : ℕ) : SphereWedge N Unit :=
  SphereWedge.mk () fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- The loop of the identity of the sphere. -/
def identityLoop (N : ℕ) : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base :=
  ⟨⟨SphereWedge.mk (), SphereWedge.continuous_mk ()⟩, fun _ hy => SphereWedge.mk_eq_base hy⟩

/-- The chain of a loop of the sphere. -/
def loopChain (f : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base) :
    singularChains (SphereWedge N Unit) N :=
  pushChain (extend f) N (cubeChain N)

theorem half_mem_cubeInterior (N : ℕ) :
    (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ : Fin N → I) ∈ cubeInterior N := fun _ => by
  constructor <;> intro h <;> have := congrArg Subtype.val h <;> norm_num at this

/-- Only the points of the interior of the cube are sent to the centre. -/
theorem mk_eq_centre_iff {q : Fin N → I} :
    SphereWedge.mk () q = centre N ↔ q = fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : cubeToOnePoint q = cubeToOnePoint fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ :=
    congrArg (sphereWedgeHomeomorphOnePoint N) h
  by_cases hq : q ∈ cubeInterior N
  · rw [cubeToOnePoint, cubeToOnePoint, dif_pos hq, dif_pos (half_mem_cubeInterior N),
      OnePoint.coe_eq_coe] at h'
    have := congrArg toCube h'
    rwa [toCube_ofCube, toCube_ofCube] at this
  · rw [cubeToOnePoint, cubeToOnePoint, dif_neg hq, dif_pos (half_mem_cubeInterior N)] at h'
    exact absurd h'.symm (OnePoint.coe_ne_infty _)

theorem base_ne_centre (N : ℕ) : SphereWedge.base ≠ centre N := fun h =>
  OnePoint.infty_ne_coe _ ((congrArg (sphereWedgeHomeomorphOnePoint N) h).trans
    (dif_pos (half_mem_cubeInterior N)))

/-- A point sent to the centre lies inside the cube. -/
theorem mem_interior_of_extend_eq_centre {f : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base}
    {y : Fin N → ℝ} (h : extend f y = centre N) (i : Fin N) : 0 < y i ∧ y i < 1 := by
  by_contra hi
  refine base_ne_centre N ((f.2 (toUnitCube N y) ⟨i, ?_⟩).symm.trans h)
  by_cases h0 : 0 < y i
  · exact .inr (projIcc_of_right_le zero_le_one (not_lt.1 fun h1 => hi ⟨h0, h1⟩))
  · exact .inl (projIcc_of_le_left zero_le_one (not_lt.1 h0))

theorem isNullAway_loopChain_const :
    IsNullAway {centre N}
      (loopChain (GenLoop.const : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base)) :=
  isNullAway_of_mem (pushChain_mem _ (fun _ => base_ne_centre N) _)

/-- Homotopic loops have chains that differ by a null chain. -/
theorem isNullAway_loopChain_sub {f g : Ω^ (Fin (N + 1))
    (SphereWedge (N + 1) Unit) SphereWedge.base}
    (h : GenLoop.Homotopic f g) : IsNullAway {centre (N + 1)} (loopChain g - loopChain f) := by
  obtain ⟨H⟩ := h
  let F : C((Fin (N + 1) → ℝ) × ℝ, SphereWedge (N + 1) Unit) :=
    ⟨fun z => H (projIcc (0 : ℝ) 1 zero_le_one z.2, toUnitCube (N + 1) z.1),
      (map_continuous H).comp ((continuous_projIcc.comp continuous_snd).prodMk
        ((toUnitCube (N + 1)).continuous.comp continuous_fst))⟩
  have h0 : F.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))) = extend f :=
    ContinuousMap.ext fun y => by
      show H (projIcc (0 : ℝ) 1 zero_le_one 0, _) = _
      rw [projIcc_left]
      exact H.apply_zero _
  have h1 : F.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ))) = extend g :=
    ContinuousMap.ext fun y => by
      show H (projIcc (0 : ℝ) 1 zero_le_one 1, _) = _
      rw [projIcc_right]
      exact H.apply_one _
  have hb := congrArg (pushChain F (N + 1)) (singularBoundary_prismChain 1 (cubeChain (N + 1)))
  rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp, h0, h1]
    at hb
  refine ⟨pushChain F (N + 1 + 1) (prismChain _ 1 (N + 1) (cubeChain (N + 1))), ?_⟩
  rw [hb, loopChain, loopChain, show ∀ a b c : singularChains (SphereWedge (N + 1) Unit) (N + 1),
    a - b - (a - b - c) = c from fun a b c => by abel]
  refine pushChain_mem_chainsWithin F
    (A := {y | ∃ i, y i = 0 ∨ y i = 1} ×ˢ Icc (0 : ℝ) 1) ?_ (prismChain_one_mem_chainsWithin ?_)
  · rintro ⟨y, s⟩ ⟨⟨i, hi⟩, -⟩ (e : _ = _)
    refine base_ne_centre (N + 1) (((H.eq_fst _ ⟨i, ?_⟩).trans (f.2 _ ⟨i, ?_⟩)).symm.trans e) <;>
      exact hi.imp (fun hi => projIcc_of_le_left zero_le_one hi.le) fun hi =>
        projIcc_of_right_le zero_le_one hi.ge
  · rw [singularBoundary_cubeChain]
    refine sum_mem fun i _ => zsmul_mem (sub_mem ?_ ?_) _
    · exact pushChain_mem (facetMap N i 1)
        (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inr (facetMap_apply_same N i 1 x)⟩) (cubeChain N)
    · exact pushChain_mem (facetMap N i 0)
        (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inl (facetMap_apply_same N i 0 x)⟩) (cubeChain N)

theorem transAt_apply_lower {X : Type} [TopologicalSpace X] {x : X} (i : Fin N)
    (f g : Ω^ (Fin N) X x) {q : Fin N → I} (h : (q i : ℝ) ≤ 1 / 2) :
    GenLoop.transAt i f g q =
      f (Function.update q i (projIcc (0 : ℝ) 1 zero_le_one (2 * q i))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  exact if_pos h

theorem transAt_apply_upper {X : Type} [TopologicalSpace X] {x : X} (i : Fin N)
    (f g : Ω^ (Fin N) X x) {q : Fin N → I} (h : 1 / 2 ≤ (q i : ℝ)) :
    GenLoop.transAt i f g q =
      g (Function.update q i (projIcc (0 : ℝ) 1 zero_le_one (2 * q i - 1))) := by
  rcases h.lt_or_eq with h | h
  · simp only [GenLoop.transAt, GenLoop.coe_copy]
    exact if_neg (not_le.2 h)
  · rw [transAt_apply_lower i f g h.ge, ← h, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (1 : ℝ) - 1 = 0 by norm_num, projIcc_right, projIcc_left]
    exact (f.2 _ ⟨i, .inr (Function.update_self _ _ _)⟩).trans
      (g.2 _ ⟨i, .inl (Function.update_self _ _ _)⟩).symm

/-- The chain of a concatenation is the sum of the two chains up to a null chain. -/
theorem isNullAway_loopChain_transAt (i : Fin (N + 1))
    (f g : Ω^ (Fin (N + 1)) (SphereWedge (N + 1) Unit) SphereWedge.base) :
    IsNullAway {centre (N + 1)}
      (loopChain (GenLoop.transAt i f g) - (loopChain f + loopChain g)) := by
  set F := extend (GenLoop.transAt i f g)
  let A : Set (Fin (N + 1) → ℝ) := F ⁻¹' {centre (N + 1)}
  have hpt : IsClosed ({centre (N + 1)} : Set (SphereWedge (N + 1) Unit)) :=
    have := (sphereWedgeHomeomorphSphere (N + 1)).symm.t2Space
    isClosed_singleton
  have hA : IsClosed A := hpt.preimage F.continuous
  have hne : ∀ y ∈ A, y i ≠ 1 / 2 := fun y hy h => by
    have hm := mem_interior_of_extend_eq_centre (show extend _ y = centre (N + 1) from hy)
    have hc : (toUnitCube (N + 1) y i : ℝ) = 1 / 2 := by
      rw [coe_toUnitCube ⟨fun j => (hm j).1.le, fun j => (hm j).2.le⟩, h]
    refine base_ne_centre (N + 1) (Eq.trans ?_ hy)
    show SphereWedge.base = GenLoop.transAt i f g (toUnitCube (N + 1) y)
    rw [transAt_apply_lower i f g hc.le, hc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
    exact (f.2 _ ⟨i, .inr (Function.update_self _ _ _)⟩).symm
  let lo : C(Fin (N + 1) → ℝ, Fin (N + 1) → ℝ) :=
    boxEmbedding (fun _ => 0) (Function.update (fun _ => 1) i (1 / 2))
  let hi : C(Fin (N + 1) → ℝ, Fin (N + 1) → ℝ) :=
    boxEmbedding (Function.update (fun _ => 0) i (1 / 2)) (fun _ => 1)
  have hlo : ∀ y j, lo y j = if j = i then y j / 2 else y j := fun y j => by
    by_cases h : j = i
    · subst h
      simp only [lo, boxEmbedding_apply, Function.update_self, if_true]
      ring
    · simp [lo, boxEmbedding_apply, Function.update_of_ne h, if_neg h]
  have hhi : ∀ y j, hi y j = if j = i then (1 + y j) / 2 else y j := fun y j => by
    by_cases h : j = i
    · subst h
      simp only [hi, boxEmbedding_apply, Function.update_self, if_true]
      ring
    · simp [hi, boxEmbedding_apply, Function.update_of_ne h, if_neg h]
  have hlom : ∀ y ∈ Icc (0 : Fin (N + 1) → ℝ) 1, lo y ∈ Icc (0 : Fin (N + 1) → ℝ) 1 := fun y hy =>
    ⟨fun j => by rw [hlo]; have := hy.1 j; split_ifs <;> simp at this ⊢ <;> linarith,
      fun j => by rw [hlo]; have := hy.1 j; have := hy.2 j; split_ifs <;> simp at * <;> linarith⟩
  have hhim : ∀ y ∈ Icc (0 : Fin (N + 1) → ℝ) 1, hi y ∈ Icc (0 : Fin (N + 1) → ℝ) 1 := fun y hy =>
    ⟨fun j => by rw [hhi]; have := hy.1 j; split_ifs <;> simp at this ⊢ <;> linarith,
      fun j => by rw [hhi]; have := hy.1 j; have := hy.2 j; split_ifs <;> simp at * <;> linarith⟩
  have hel : EqOn (F.comp lo) (extend f) (Icc (0 : Fin (N + 1) → ℝ) 1) := fun y hy => by
    have h := coe_toUnitCube (hlom y hy)
    show GenLoop.transAt i f g (toUnitCube (N + 1) (lo y)) = f (toUnitCube (N + 1) y)
    rw [transAt_apply_lower i f g (by rw [h, hlo, if_pos rfl]; linarith [show y i ≤ 1 from hy.2 i])]
    refine congrArg f (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, h, hlo, if_pos rfl, show 2 * (y j / 2) = y j by ring]
      rfl
    · rw [Function.update_of_ne hj]
      exact Subtype.ext (by rw [h, hlo, if_neg hj, coe_toUnitCube hy])
  have heh : EqOn (F.comp hi) (extend g) (Icc (0 : Fin (N + 1) → ℝ) 1) := fun y hy => by
    have h := coe_toUnitCube (hhim y hy)
    show GenLoop.transAt i f g (toUnitCube (N + 1) (hi y)) = g (toUnitCube (N + 1) y)
    rw [transAt_apply_upper i f g (by rw [h, hhi, if_pos rfl]; linarith [show 0 ≤ y i from hy.1 i])]
    refine congrArg g (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, h, hhi, if_pos rfl, show 2 * ((1 + y j) / 2) - 1 = y j by ring]
      rfl
    · rw [Function.update_of_ne hj]
      exact Subtype.ext (by rw [h, hhi, if_neg hj, coe_toUnitCube hy])
  have key : IsNullAway A (cubeChain (N + 1) -
      pushChain lo (N + 1) (cubeChain (N + 1)) - pushChain hi (N + 1) (cubeChain (N + 1))) := by
    have hsplit : A = (A ∩ {y | y i ≤ 1 / 2}) ∪ (A ∩ {y | 1 / 2 ≤ y i}) := by
      rw [← inter_union_distrib_left,
        show {y : Fin (N + 1) → ℝ | y i ≤ 1 / 2} ∪ {y | 1 / 2 ≤ y i} = univ from
          eq_univ_of_forall fun y => (le_total (y i) (1 / 2) : _ ∨ _), inter_univ]
    rw [hsplit]
    refine IsNullAway.union_of_disjoint (hA.inter (isClosed_le
      (continuous_apply i) continuous_const))
      (hA.inter (isClosed_le continuous_const (continuous_apply i)))
      (disjoint_left.2 fun y hy hy' => hne y hy.1 (le_antisymm hy.2 hy'.2)) ?_ ?_
    · refine (isNullAway_cubeChain_sub_boxEmbedding_of_subset (fun _ => le_rfl) (fun j => ?_)
        fun y hy j => ?_).sub (isNullAway_of_mem ?_)
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; norm_num
        · rw [Function.update_of_ne hj]
      · have hm := mem_interior_of_extend_eq_centre (show extend _ y = centre (N + 1) from hy.1) j
        refine ⟨hm.1, ?_⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact lt_of_le_of_ne hy.2 (hne y hy.1)
        · rw [Function.update_of_ne hj]; exact hm.2
      · refine pushChain_mem_chainsWithin hi (A := Icc 0 1)
          (B := (A ∩ {y | y i ≤ 1 / 2})ᶜ) (fun y hy h => ?_) (cubeChain_mem_chainsWithin _)
        have h' : hi y i ≤ 1 / 2 := h.2
        rw [hhi, if_pos rfl] at h'
        refine hne _ h.1 ?_
        rw [hhi, if_pos rfl]
        linarith [show 0 ≤ y i from hy.1 i]
    · rw [sub_right_comm]
      refine (isNullAway_cubeChain_sub_boxEmbedding_of_subset (fun j => ?_) (fun _ => le_rfl)
        fun y hy j => ?_).sub (isNullAway_of_mem ?_)
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; norm_num
        · rw [Function.update_of_ne hj]
      · have hm := mem_interior_of_extend_eq_centre (show extend _ y = centre (N + 1) from hy.1) j
        refine ⟨?_, hm.2⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact lt_of_le_of_ne hy.2 (hne y hy.1).symm
        · rw [Function.update_of_ne hj]; exact hm.1
      · refine pushChain_mem_chainsWithin lo (A := Icc 0 1)
          (B := (A ∩ {y | 1 / 2 ≤ y i})ᶜ) (fun y hy h => ?_) (cubeChain_mem_chainsWithin _)
        have h' : 1 / 2 ≤ lo y i := h.2
        rw [hlo, if_pos rfl] at h'
        refine hne _ h.1 ?_
        rw [hlo, if_pos rfl]
        linarith [show y i ≤ 1 from hy.2 i]
  have hk := key.pushChain F (B := {centre (N + 1)}) fun y hy => hy
  rw [map_sub, map_sub, ← pushChain_comp, ← pushChain_comp,
    pushChain_congr hel (cubeChain_mem_chainsWithin _),
    pushChain_congr heh (cubeChain_mem_chainsWithin _), sub_sub] at hk
  exact hk

/-- The open cube. -/
def openCube (N : ℕ) : Set (Fin N → ℝ) := {y | ∀ i, 0 < y i ∧ y i < 1}

theorem isOpen_openCube (N : ℕ) : IsOpen (openCube N) := by
  rw [show openCube N = ⋂ i, {y : Fin N → ℝ | 0 < y i} ∩ {y | y i < 1} from
    Set.ext fun y => by simp [openCube]]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

/-- The chain of a loop is a cycle away from the centre. -/
theorem isCycleAway_loopChain (f : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base) :
    IsCycleAway {centre N} (loopChain f) := by
  cases N with
  | zero => exact isCycleAway_zero _
  | succ N =>
    refine IsCycleAway.pushChain (extend f) (A := {y | ∃ i, y i = 0 ∨ y i = 1}ᶜ) ?_ ?_
    · intro y hy
      rw [compl_compl] at hy
      obtain ⟨i, hi⟩ := hy
      exact fun e => base_ne_centre (N + 1) ((f.2 _ ⟨i, hi.imp
        (fun hi => projIcc_of_le_left zero_le_one hi.le)
        (fun hi => projIcc_of_right_le zero_le_one hi.ge)⟩).symm.trans e)
    · rw [isCycleAway_succ, singularBoundary_cubeChain, compl_compl]
      refine sum_mem fun i _ => zsmul_mem (sub_mem ?_ ?_) _
      · exact pushChain_mem (facetMap N i 1)
          (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inr (facetMap_apply_same N i 1 x)⟩) (cubeChain N)
      · exact pushChain_mem (facetMap N i 0)
          (fun x => Set.mem_ofPred_eq ▸ ⟨i, .inl (facetMap_apply_same N i 0 x)⟩) (cubeChain N)

/-- If a multiple of the chain of the identity loop differs from `d` times the chain of a loop by
a null chain, then `d` divides the multiplier. -/
theorem dvd_of_isNullAway_sub {m d : ℤ} {f : Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base}
    (h : IsNullAway {centre N} (m • loopChain (identityLoop N) - d • loopChain f)) : d ∣ m := by
  have := (sphereWedgeHomeomorphSphere N).symm.t2Space
  let U : Set (SphereWedge N Unit) := {SphereWedge.base}ᶜ
  have hcU : ({centre N} : Set (SphereWedge N Unit)) ⊆ interior U := by
    rw [isOpen_compl_singleton.interior_eq, singleton_subset_iff]
    exact (base_ne_centre N).symm
  have hcV : ({cubeCenter N} : Set (Fin N → ℝ)) ⊆ interior (openCube N) := by
    rw [(isOpen_openCube N).interior_eq, singleton_subset_iff]
    exact fun i => by norm_num [cubeCenter]
  obtain ⟨z, hz, hzz⟩ :=
    exists_pushChain_isNullAway_sub isClosed_singleton hcV (isCycleAway_cubeChain_center N)
  have hin : ∀ y : openCube N, toUnitCube N y.1 ∈ cubeInterior N := fun y i => by
    have e := coe_toUnitCube (y := y.1) ⟨fun j => (y.2 j).1.le, fun j => (y.2 j).2.le⟩ i
    constructor <;> intro he <;> rw [he] at e <;> simp at e <;>
      linarith [(y.2 i).1, (y.2 i).2]
  have hout : MapsTo (extend (identityLoop N)) ({cubeCenter N}ᶜ) ({centre N}ᶜ) := fun y hy he => by
    refine hy (funext fun i => ?_)
    have hm := mem_interior_of_extend_eq_centre (show extend _ y = centre N from he)
    rw [← coe_toUnitCube ⟨fun j => (hm j).1.le, fun j => (hm j).2.le⟩ i,
      congrFun (mk_eq_centre_iff.1 he) i]
    rfl
  let p : C(openCube N, U) :=
    ⟨fun y => ⟨extend (identityLoop N) y.1, fun he =>
      OnePoint.coe_ne_infty _ ((dif_pos (hin y)).symm.trans
        (congrArg (sphereWedgeHomeomorphOnePoint N) he))⟩,
      ((extend (identityLoop N)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hne : ∀ x : U, sphereWedgeHomeomorphOnePoint N x.1 ∈
    range ((↑) : (Fin N → ℝ) → OnePoint _) :=
    fun x => OnePoint.ne_infty_iff_exists.1 fun he =>
      x.2 ((sphereWedgeHomeomorphOnePoint N).injective he)
  let c := (OnePoint.isOpenEmbedding_coe (X := Fin N → ℝ)).isEmbedding.toHomeomorph
  let back : C(U, Fin N → ℝ) :=
    ⟨fun x i => (toCube (c.symm ⟨_, hne x⟩) i : ℝ), continuous_pi fun i =>
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_toCube.comp
        (c.symm.continuous.comp (((sphereWedgeHomeomorphOnePoint N).continuous.comp
          continuous_subtype_val).subtype_mk hne))))⟩
  have hback : ∀ (q : cubeInterior N) (x : U), x.1 = SphereWedge.mk () q.1 →
      back x = fun i => (q.1 i : ℝ) := fun q x hx => funext fun i => by
    have e : c.symm ⟨_, hne x⟩ = ofCube q := c.injective <| by
      rw [c.apply_symm_apply]
      exact Subtype.ext ((congrArg (sphereWedgeHomeomorphOnePoint N) hx).trans (dif_pos q.2))
    show (toCube (c.symm ⟨_, hne x⟩) i : ℝ) = _
    rw [e, toCube_ofCube]
  have hpb : back.comp p = subtypeInclusion (openCube N) := ContinuousMap.ext fun y =>
    (hback ⟨_, hin y⟩ (p y) rfl).trans
      (funext fun i => coe_toUnitCube ⟨fun j => (y.2 j).1.le, fun j => (y.2 j).2.le⟩ i)
  have hbm : MapsTo back (((↑) : U → SphereWedge N Unit) ⁻¹' {centre N})ᶜ ({cubeCenter N}ᶜ) := by
    rintro ⟨x, hx⟩ hxc he
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨u, q⟩ | u
      · by_cases hq : q ∈ cubeInterior N
        · refine hxc (congrArg (SphereWedge.mk ()) (funext fun i => Subtype.ext ?_))
          exact (congrFun (hback ⟨q, hq⟩ ⟨_, hx⟩ rfl) i).symm.trans (congrFun he i)
        · simp only [cubeInterior, Set.mem_ofPred_eq, not_forall] at hq
          obtain ⟨i, hi⟩ := hq
          exact hx (SphereWedge.mk_eq_base ⟨i, or_iff_not_imp_left.2 fun h0 =>
            by_contra fun h1 => hi ⟨h0, h1⟩⟩)
      · exact hx rfl
  have hp : MapsTo p (((↑) : openCube N → Fin N → ℝ) ⁻¹' {cubeCenter N})ᶜ
      (((↑) : U → SphereWedge N Unit) ⁻¹' {centre N})ᶜ := fun y hy he => hout hy he
  obtain ⟨w, hw, hww⟩ :=
    exists_pushChain_isNullAway_sub isClosed_singleton hcU (isCycleAway_loopChain f)
  have hn : IsNullAway {centre N}
      (pushChain (subtypeInclusion U) N (m • pushChain p N z - d • w)) := by
    have h' := ((hzz.pushChain (extend (identityLoop N)) hout).zsmul m).sub (hww.zsmul d)
    rw [map_sub, ← pushChain_comp, zsmul_sub, zsmul_sub] at h'
    have h'' := h.sub h'
    rw [loopChain, show ∀ a b c e : singularChains (SphereWedge N Unit) N,
      a - b - (a - c - (b - e)) = c - e from fun a b c e => by abel] at h''
    rwa [map_sub, map_zsmul, map_zsmul, ← pushChain_comp]
  have hmw : IsCycleAway (((↑) : U → SphereWedge N Unit) ⁻¹' {centre N})
      (m • pushChain p N z - d • w) := ((hz.pushChain p hp).zsmul m).sub (hw.zsmul d)
  have h1 := (IsNullAway.of_pushChain isClosed_singleton hcU hmw hn).pushChain back hbm
  rw [map_sub, map_zsmul, map_zsmul, ← pushChain_comp, hpb] at h1
  have h2 := (hzz.zsmul m).add h1
  rw [zsmul_sub, show ∀ a b c : singularChains (Fin N → ℝ) N, a - b + (b - c) = a - c from
    fun a b c => by abel] at h2
  exact dvd_of_isNullAway_cubeChain_sub N m d _ (hw.pushChain back hbm) h2

/-- If a multiple of the chain of the identity loop is null away from the centre, it is the zero
multiple. -/
theorem eq_zero_of_isNullAway {m : ℤ}
    (h : IsNullAway {centre N} (m • loopChain (identityLoop N))) : m = 0 :=
  zero_dvd_iff.1 (dvd_of_isNullAway_sub (f := GenLoop.const) (by rwa [zero_zsmul, sub_zero]))

/-- The `m`-fold concatenation of the identity loop of a sphere in one coordinate. -/
def multipleLoop (i : Fin N) : ℕ → Ω^ (Fin N) (SphereWedge N Unit) SphereWedge.base
  | 0 => GenLoop.const
  | m + 1 => GenLoop.transAt i (multipleLoop i m) (identityLoop N)

/-- No positive multiple of the identity loop of a sphere is null-homotopic. -/
theorem not_homotopic_multipleLoop {n : ℕ} (i : Fin n) {m : ℕ} (hm : m ≠ 0) :
    ¬ GenLoop.Homotopic (multipleLoop i m) GenLoop.const := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  intro h
  have hs : ∀ k, IsNullAway {centre (N + 1)}
      (loopChain (multipleLoop i k) - (k : ℤ) • loopChain (identityLoop (N + 1))) := by
    intro k
    induction k with
    | zero => simpa [multipleLoop] using isNullAway_loopChain_const
    | succ k ih =>
      have := (isNullAway_loopChain_transAt i (multipleLoop i k) (identityLoop (N + 1))).add ih
      rw [multipleLoop]
      push_cast
      rw [add_zsmul, one_zsmul]
      convert this using 1
      abel
  have := (isNullAway_loopChain_const.sub (isNullAway_loopChain_sub h)).sub (hs m)
  rw [show ∀ a b c : singularChains (SphereWedge (N + 1) Unit) (N + 1),
    a - (a - b) - (b - c) = c from fun a b c => by abel] at this
  exact hm (Int.ofNat_eq_zero.1 (eq_zero_of_isNullAway this))

end CubeLoop

end Canon

end
