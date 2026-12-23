import Canon.AlgebraicTopology.SingularHomology.Reduced
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Published2.SingularHomology.Prism
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Tests for the prism operator

* The simplex with a given list of vertices: it sends the vertices of the standard simplex to the
  vertices in the list, those of the bottom lying at time `0` and those of the top at time `1`, and it
  is affine.  The simplices of the subdivision cover the prism.
* The `i`-th singular simplex of the prism operator is the `i`-th map of the simplicial homotopy
  that Mathlib attaches to `F`.
* The prism operator is a chain homotopy: `∂ P + P ∂ = g_* - f_*`.
* On the chains of Mathlib's singular complex it is the operator `TopCat.Homotopy.prismOperator`.
* A point is sent to its track under the homotopy.  Over a point the two simplices of the prism
  over an edge cancel.
-/

noncomputable section

universe v u

namespace Published2.SingularHomology.PrismSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

section Simplices

variable {m n : ℕ}

/-- The map sends the vertex `j` of the standard simplex to `tⱼ`, here a vertex of the bottom. -/
theorem prismSimplex_bottom (t : Fin (m + 1) → Fin 2 × Fin (n + 1)) (j : Fin (m + 1))
    (k : Fin (n + 1)) (h : t j = (0, k)) :
    prismSimplex t (stdSimplex.vertex j) = (0, stdSimplex.vertex k) := by
  change (stdSimplexHomeomorphUnitInterval (stdSimplex.map _ _), stdSimplex.map _ _) = _
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Function.comp_apply, Function.comp_apply, h]
  exact congrArg (Prod.mk · _) stdSimplexHomeomorphUnitInterval_zero

/-- The map sends the vertex `j` of the standard simplex to `tⱼ`, here a vertex of the top. -/
theorem prismSimplex_top (t : Fin (m + 1) → Fin 2 × Fin (n + 1)) (j : Fin (m + 1))
    (k : Fin (n + 1)) (h : t j = (1, k)) :
    prismSimplex t (stdSimplex.vertex j) = (1, stdSimplex.vertex k) := by
  change (stdSimplexHomeomorphUnitInterval (stdSimplex.map _ _), stdSimplex.map _ _) = _
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Function.comp_apply, Function.comp_apply, h]
  exact congrArg (Prod.mk · _) stdSimplexHomeomorphUnitInterval_one

/-- The map is affine in the height: the height is the sum of the coordinates at the vertices of
the top. -/
theorem prismSimplex_height (t : Fin (m + 1) → Fin 2 × Fin (n + 1))
    (s : stdSimplex ℝ (Fin (m + 1))) :
    ((prismSimplex t s).1 : ℝ) = ∑ j, if (t j).1 = 1 then s j else 0 := by
  change (stdSimplex.map _ s) 1 = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rfl

/-- The map is affine in the base: the coordinate at `k` is the sum of the coordinates at the
vertices over `k`. -/
theorem prismSimplex_base (t : Fin (m + 1) → Fin 2 × Fin (n + 1))
    (s : stdSimplex ℝ (Fin (m + 1))) (k : Fin (n + 1)) :
    (prismSimplex t s).2 k = ∑ j, if (t j).2 = k then s j else 0 := by
  change (stdSimplex.map _ s) k = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rfl

/-- The list of vertices of the `i`-th simplex of the subdivision of the prism. -/
abbrev list (n : ℕ) (i : Fin (n + 1)) : Fin (n + 2) → Fin 2 × Fin (n + 1) :=
  Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i

theorem list_fst (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (list n i j).1 = if j ≤ i.castSucc then 0 else 1 := by
  unfold list Prism.vertices
  split_ifs <;> rfl

theorem list_snd (i : Fin (n + 1)) (j : Fin (n + 2)) : (list n i j).2 = i.predAbove j := by
  unfold list Prism.vertices
  split_ifs <;> rfl

/-- The simplices cover the prism. -/
theorem iUnion_range_prismSimplex (n : ℕ) :
    ⋃ i, Set.range (prismSimplex (list n i)) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨t, x⟩ => Set.mem_iUnion.2 ?_
  -- `c i` is the weight of the vertices after `i`; take the first `i` with `c i ≤ t`
  let c : Fin (n + 1) → ℝ := fun i => ∑ k, if i < k then x k else 0
  have hc : c (Fin.last n) ≤ t := by
    have : c (Fin.last n) = 0 := Finset.sum_eq_zero fun k _ => if_neg (not_lt.2 k.le_last)
    rw [this]
    exact t.2.1
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | c i ≤ t} ⟨_, hc⟩
  have hsum : c i + x i = ∑ k, if i ≤ k then x k else 0 := by
    rw [← Fintype.sum_ite_eq' i (fun k => x k), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with h | h | h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [h.not_gt, h.not_ge, h.ne]
  have hi' : t ≤ c i + x i := by
    rw [hsum]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using t.2.2
    · refine (not_le.1 fun h => hmin j.castSucc h j.castSucc_lt_succ).le.trans_eq ?_
      exact Finset.sum_congr rfl fun k _ => if_congr Fin.castSucc_lt_iff_succ_le rfl rfl
  let a : ℝ := t - c i
  let s : Fin (n + 2) → ℝ := i.succ.insertNth a fun k => x k - if k = i then a else 0
  have hs : s ∈ stdSimplex ℝ (Fin (n + 2)) := by
    refine ⟨(Fin.forall_iff_succAbove i.succ).2 ⟨?_, fun k => ?_⟩, ?_⟩
    · simpa [s, a] using hi
    · by_cases h : k = i
      · subst h
        simp only [s, a, Fin.insertNth_apply_succAbove, if_true]
        linarith
      · simp [s, h]
    · rw [Fin.sum_univ_succAbove _ i.succ]
      simp [s]
  have hp (k : Fin (n + 1)) : i.predAbove (i.succ.succAbove k) = k := by
    rcases le_or_gt k i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
        Fin.predAbove_castSucc_of_le _ _ h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
        Fin.predAbove_succ_of_le _ _ h.le]
  have hl (k : Fin (n + 1)) : i.castSucc < i.succ.succAbove k ↔ i < k := by
    rcases le_or_gt k i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h)]
      exact Fin.castSucc_lt_castSucc_iff
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
      exact iff_of_true (Fin.castSucc_lt_succ_iff.2 h.le) h
  refine ⟨i, ⟨s, hs⟩, Prod.ext (Subtype.ext ?_) (stdSimplex.ext (funext fun k => ?_))⟩
  · rw [prismSimplex_height]
    have hj (j : Fin (n + 2)) : (list n i j).1 = 1 ↔ i.castSucc < j := by
      rw [list_fst]
      split_ifs with h <;> simp_all
    simp only [hj]
    change ∑ j, (if i.castSucc < j then s j else 0) = t
    rw [Fin.sum_univ_succAbove _ i.succ, if_pos i.castSucc_lt_succ]
    simp only [hl, s, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have : ∀ k, (if i < k then x k - (if k = i then a else 0) else 0) = if i < k then x k else 0 := by
      intro k
      split_ifs with h h' <;> simp_all
    simp only [this]
    exact sub_add_cancel _ _
  · rw [prismSimplex_base]
    simp only [list_snd]
    change ∑ j, (if i.predAbove j = k then s j else 0) = x k
    rw [Fin.sum_univ_succAbove _ i.succ]
    simp only [hp, s, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Fin.predAbove_succ_self]
    by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]

end Simplices

section Mathlib

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

/-- The singular `n`-simplices of a space. -/
abbrev Simplex (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

/-- The simplicial homotopy between the maps of singular simplicial sets that Mathlib attaches to a
homotopy of continuous maps. -/
abbrev simplicialHomotopy (F : f.Homotopy g) :
    SimplicialObject.Homotopy (TopCat.toSSet.map (TopCat.ofHom f))
      (TopCat.toSSet.map (TopCat.ofHom g)) :=
  (TopCat.Homotopy.toSSet (f := TopCat.ofHom f) (g := TopCat.ofHom g) F).toSimplicialObjectHomotopy

/-- The simplex of the interval that belongs to a monotone map `φ` to `{0, 1}` is affine, with the
vertices `φ j`. -/
theorem toSSetObjI_app {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋1⦌) (z : stdSimplex ℝ (Fin (m + 1))) :
    TopCat.I.{u}.toSSetObjEquiv (op ⦋m⦌) (SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋m⦌)
        (SSet.stdSimplex.objEquiv.symm φ)) z =
      TopCat.stdSimplexHomeomorphI (stdSimplex.map φ.toOrderHom z) := by
  have h : (SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm φ)).down =
      SSet.toTopSimplex.inv.app _ ≫ SSet.toTop.map (SSet.stdSimplex.map φ) ≫
        SSet.stdSimplex.toTopObjIsoI.hom := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (sSetTopAdj_unit_app_app_down _ (op ⦋m⦌)
      (SSet.stdSimplex.objEquiv.{u}.symm φ)))
    rw [SSet.stdSimplex.toSSetObjI, Adjunction.homEquiv_unit]
    rfl
  change ConcreteCategory.hom (SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋m⦌)
    (SSet.stdSimplex.objEquiv.symm φ)).down (ULift.up z) = _
  rw [h]
  change TopCat.stdSimplexHomeomorphI (SimplexCategory.toTopHomeo.{u} ⦋1⦌ (SSet.toTop.map
    (SSet.stdSimplex.map φ) ((SimplexCategory.toTopHomeo.{u} ⦋m⦌).symm z))) = _
  rw [← SimplexCategory.toTopHomeo_symm_naturality_apply, Homeomorph.apply_symm_apply]
  rfl

/-- A pair of singular simplices is a singular simplex of the product. -/
theorem μ_app (X Y : TopCat.{u}) {m : ℕ} (c : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y) _⦋m⦌)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    (X ⊗ Y).toSSetObjEquiv (op ⦋m⦌) ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app (op ⦋m⦌) c) z =
      (X.toSSetObjEquiv (op ⦋m⦌) c.1 z, Y.toSSetObjEquiv (op ⦋m⦌) c.2 z) := by
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Functor.Monoidal.μ_fst TopCat.toSSet.{u} X Y) (op ⦋m⦌)) c
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Functor.Monoidal.μ_snd TopCat.toSSet.{u} X Y) (op ⦋m⦌)) c
  refine Prod.ext ?_ ?_
  · exact congrArg (fun s => X.toSSetObjEquiv (op ⦋m⦌) s z) h₁
  · exact congrArg (fun s => Y.toSSetObjEquiv (op ⦋m⦌) s z) h₂

/-- The `i`-th map of Mathlib's simplicial homotopy sends a singular simplex `s` to `F ∘ (1 × s)` on
the `i`-th simplex of the prism. -/
theorem simplicialHomotopy_h (F : f.Homotopy g) {n : ℕ} (i : Fin (n + 1)) (s : Simplex X n) :
    (simplicialHomotopy F).h i s = ((TopCat.of Y).toSSetObjEquiv (op ⦋n + 1⦌)).symm
      (F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap
        ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)).comp (prismSimplex (list n i)))) := by
  apply ((TopCat.of Y).toSSetObjEquiv (op ⦋n + 1⦌)).injective
  rw [Equiv.apply_symm_apply]
  ext z
  let c : (TopCat.toSSet.obj (TopCat.of X) ⊗ TopCat.toSSet.obj TopCat.I.{u}) _⦋n + 1⦌ :=
    ⟨(TopCat.toSSet.obj (TopCat.of X)).σ i s,
      SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋n + 1⦌) (SSet.stdSimplex.objMk₁ i.succ.castSucc)⟩
  refine (congrArg (fun p : ↑(TopCat.of X ⊗ TopCat.I.{u}) => F (TopCat.I.homeomorph p.2, p.1))
    (μ_app (TopCat.of X) TopCat.I.{u} c z)).trans (congrArg F (Prod.ext ?_ ?_))
  · refine (congrArg TopCat.I.homeomorph (toSSetObjI_app (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)) z)).trans ?_
    refine congrArg stdSimplexHomeomorphUnitInterval (congrArg (stdSimplex.map · z) ?_)
    funext j
    exact (if_congr (Fin.castSucc_lt_castSucc_iff.trans Fin.le_castSucc_iff.symm) rfl rfl).trans
      (list_fst i j).symm
  · refine congrArg ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s)
      (congrArg (stdSimplex.map · z) (?_ : i.predAbove = Prod.snd ∘ list n i))
    funext j
    exact (list_snd i j).symm

end Mathlib

section Chains

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)}

/-- The prism operator, as a linear map between the modules of finitely supported functions on the
singular simplices. -/
def prism (F : f.Homotopy g) (n : ℕ) : (Simplex X n →₀ R) →ₗ[R] (Simplex Y (n + 1) →₀ R) :=
  prismOperator R F n

/-- The prism operator is the alternating sum of the maps of Mathlib's simplicial homotopy. -/
theorem prism_single (F : f.Homotopy g) (n : ℕ) (s : Simplex X n) (r : R) :
    prism R F n (Finsupp.single s r) =
      ∑ i : Fin (n + 1), Finsupp.single ((simplicialHomotopy F).h i s) ((-1) ^ (i : ℕ) * r) := by
  simp only [simplicialHomotopy_h]
  refine (Finsupp.linearCombination_single R r s).trans ?_
  rw [Prism.operator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_comm]
  simp

/-- The same formula for morphisms of modules. -/
theorem ofHom_prism (F : f.Homotopy g) (n : ℕ) :
    ModuleCat.ofHom (prism R F n) = ∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      ((simplicialHomotopy F).whiskerRight (TopCat.freeModuleFunctor R)).h k := by
  have h : prism R F n = ∑ k : Fin (n + 1),
      ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.lmapDomain R R ((simplicialHomotopy F).h k) := by
    refine Finsupp.lhom_ext fun s r => ?_
    rw [prism_single, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.smul_single]
    simp
  let e := (ModuleCat.homAddEquiv (M := ModuleCat.of R (Simplex X n →₀ R))
    (N := ModuleCat.of R (Simplex Y (n + 1) →₀ R))).symm
  rw [h]
  exact (map_sum e _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul e _ _)

/-- The chain homotopy that Mathlib attaches to the simplicial homotopy is minus the prism
operator. -/
theorem toChainHomotopy_hom (F : f.Homotopy g) (n : ℕ) :
    ((simplicialHomotopy F).whiskerRight (TopCat.freeModuleFunctor R)).toChainHomotopy.hom
      n (n + 1) = -ModuleCat.ofHom (prism R F n) := by
  rw [ofHom_prism]
  exact SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ _

/-- The prism operator `P` of a homotopy from `f` to `g` is a chain homotopy:
`∂ P + P ∂ = g_* - f_*` in positive degrees. -/
theorem prismOperator_boundary (F : f.Homotopy g) (n : ℕ) :
    ModuleCat.ofHom (prismOperator R F (n + 1)) ≫
        ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).d (n + 2) (n + 1) +
      ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n ≫
        ModuleCat.ofHom (prismOperator R F n) =
    ((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f (n + 1) -
      ((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f (n + 1) := by
  have h := ((simplicialHomotopy F).whiskerRight
    (TopCat.freeModuleFunctor R)).toChainHomotopy.comm (n + 1)
  rw [dNext_eq (i' := n) (w := by simp), prevD_eq (j' := n + 2) (w := by simp),
    toChainHomotopy_hom, toChainHomotopy_hom] at h
  have h' : ((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f (n + 1) =
      ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n ≫
        (-ModuleCat.ofHom (prismOperator R F n)) +
      (-ModuleCat.ofHom (prismOperator R F (n + 1))) ≫
        ((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).d (n + 2) (n + 1) +
      ((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f (n + 1) := h
  rw [h', Preadditive.comp_neg, Preadditive.neg_comp]
  abel

/-- The prism operator sends a point to its track under the homotopy, a `1`-simplex that starts at
the image under `f` and ends at the image under `g`. -/
theorem prism_zero (F : f.Homotopy g) (x : Simplex X 0) :
    ∃ p : Simplex Y 1, prism R F 0 (Finsupp.single x 1) = Finsupp.single p 1 ∧
      ∀ s, (TopCat.of Y).toSSetObjEquiv (op ⦋1⦌) p s = F (stdSimplexHomeomorphUnitInterval s,
        (TopCat.of X).toSSetObjEquiv (op ⦋0⦌) x (stdSimplex.vertex 0)) := by
  refine ⟨(simplicialHomotopy F).h 0 x, by simp [prism_single], fun s => ?_⟩
  rw [simplicialHomotopy_h, Equiv.apply_symm_apply]
  refine congrArg F (Prod.ext ?_ (congrArg ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌) x)
    (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)))
  refine congrArg stdSimplexHomeomorphUnitInterval ((congrArg (stdSimplex.map · s)
    (?_ : Prod.fst ∘ list 0 0 = id)).trans (stdSimplex.map_id_apply s))
  funext j
  fin_cases j <;> rfl

/-- A homotopy between the constant maps from a point to the ends `0` and `1` of the interval is sent
to a path that starts at `0`. -/
theorem prismOperator_start (F : (ContinuousMap.const PUnit.{1} (0 : unitInterval)).Homotopy
      (ContinuousMap.const PUnit.{1} 1))
    (x : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌)
    (p : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌)
    (h : prismOperator ℤ F 0 (Finsupp.single x (1 : ℤ)) = Finsupp.single p (1 : ℤ)) :
    (TopCat.of unitInterval).toSSetObjEquiv (op ⦋1⦌) p (stdSimplex.vertex 0) = 0 := by
  obtain ⟨q, hq, hF⟩ := prism_zero ℤ F x
  rw [← Finsupp.single_left_injective one_ne_zero (hq.symm.trans h), hF,
    stdSimplexHomeomorphUnitInterval_zero]
  exact F.apply_zero _

/-- Over a point, the two simplices of the prism over an edge are the same constant simplex, with
opposite signs. -/
theorem prismOperator_point :
    prismOperator ℤ (ContinuousMap.Homotopy.refl (ContinuousMap.id PUnit.{1})) 1 = 0 := by
  refine Finsupp.lhom_ext fun s r => ?_
  refine (prism_single ℤ _ 1 s r).trans ?_
  have h (a b : Simplex PUnit.{1} 2) : a = b :=
    ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
  rw [Fin.sum_univ_two, h ((simplicialHomotopy _).h 1 s) ((simplicialHomotopy _).h 0 s),
    ← Finsupp.single_add]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, add_neg_cancel,
    Finsupp.single_zero]
  rfl

end Chains

section SingularComplex

open Limits AlgebraicTopology

variable (R : Type u) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)}

/-- The singular `n`-chains of `X` in Mathlib's singular complex with coefficients in `R`, a
coproduct of copies of `R`. -/
abbrev CoproductChain (X : Type u) [TopologicalSpace X] (n : ℕ) : ModuleCat.{u} R :=
  (sigmaConst.obj (ModuleCat.of R R)).obj (Simplex X n)

/-- The chains of Mathlib's complex as finitely supported functions on the singular simplices. -/
abbrev chainEquiv (X : Type u) [TopologicalSpace X] (n : ℕ) :
    CoproductChain R X n ≃ₗ[R] (Simplex X n →₀ R) :=
  sigmaConstLinearEquivFinsupp.{u, u, u} (Simplex X n) (ModuleCat.of R R)

/-- The prism operator on the chains of Mathlib's complex, which comes from Mathlib's chain
homotopy. -/
abbrev coproductPrism (F : f.Homotopy g) (n : ℕ) : CoproductChain R X n ⟶ CoproductChain R Y (n + 1) :=
  TopCat.Homotopy.prismOperator R (f := TopCat.ofHom f) (g := TopCat.ofHom g) F n

theorem coproductPrism_eq (F : f.Homotopy g) (n : ℕ) : coproductPrism R F n =
    ∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (sigmaConst.obj (ModuleCat.of R R)).map ((simplicialHomotopy F).h k) :=
  (congrArg Neg.neg (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq
    ((simplicialHomotopy F).whiskerRight (sigmaConst.obj (ModuleCat.of R R))) n)).trans (neg_neg _)

/-- The prism operator is the operator `TopCat.Homotopy.prismOperator` on the chains of Mathlib's
singular complex. -/
theorem chainEquiv_prismOperator (F : f.Homotopy g) (n : ℕ) (c : CoproductChain R X n) :
    chainEquiv R Y (n + 1) ((coproductPrism R F n).hom c) =
      prismOperator R F n (chainEquiv R X n c) := by
  suffices h : (chainEquiv R Y (n + 1)).toLinearMap ∘ₗ (coproductPrism R F n).hom ∘ₗ
      (chainEquiv R X n).symm.toLinearMap = prism R F n by
    refine Eq.trans ?_ (DFunLike.congr_fun h (chainEquiv R X n c))
    simp
  refine Finsupp.lhom_ext fun s r => ?_
  have hs : (chainEquiv R X n).symm (Finsupp.single s r) =
      (Sigma.ι (fun _ : Simplex X n => ModuleCat.of R R) s).hom r :=
    (LinearEquiv.symm_apply_eq _).2 (sigmaConstLinearEquivFinsupp_ι _ (ModuleCat.of R R) s r).symm
  rw [prism_single, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, hs, coproductPrism_eq, ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Sigma.ι (fun _ : Simplex X n => ModuleCat.of R R) s ≫
      (sigmaConst.obj (ModuleCat.of R R)).map ((simplicialHomotopy F).h i) =
      Sigma.ι (fun _ : Simplex Y (n + 1) => ModuleCat.of R R) ((simplicialHomotopy F).h i s) :=
    (Sigma.ι_comp_map' _ _ s).trans (Category.id_comp _)
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul]
  refine (congrArg (fun φ => (-1 : ℤ) ^ (i : ℕ) • chainEquiv R Y (n + 1) (φ.hom r)) hi).trans ?_
  rw [sigmaConstLinearEquivFinsupp_ι]
  simp

end SingularComplex

end Published2.SingularHomology.PrismSanity

end
