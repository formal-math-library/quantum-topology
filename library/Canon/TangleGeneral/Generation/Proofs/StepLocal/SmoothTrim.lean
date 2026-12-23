import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Canon.TangleGeneral.Higher.Proofs.Cap.CutDown
import Canon.TangleGeneral.Smoothing.Proofs.MarkLabel
import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze

/-!
# Trimming smooth marked families

A smooth rate in `(0, 1]` shrinks the intervals of a smooth family of marked curves about their
centres and the family is cut down to the new boxes: this is the trimming of its family of
members, and it comes from a marked family.  Trimming by rates between one half and one is a
homotopy from the identity to halving, so a subcomplex of marked families which such trimmings keep
includes by a weak equivalence in a larger one which they keep and halving sends into it.

## Main definitions

* `TangleGeneral.Generation.trimIntervals`: intervals shrunk by a rate.
* `TangleGeneral.Generation.trimSimplex σ r`: the trimmed marked family.

## Main results

* `TangleGeneral.Generation.simplexMembers_trimSimplex`: it is trimmed member by member.
* `TangleGeneral.Generation.isWeakEquivalence_homOfLE_of_trim`: the weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Excision (trimLo trimHi le_trimLo trimHi_le trimLo_lt_trimHi monotone_trimLo
  monotone_trimHi timesInside regridMember)
open TangleGeneral.Higher (rampRate isSmooth_rampRate rampRate_map rampRate_zero rampRate_one)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap regridLabels
  label_regridLabels_of_mem label_regridLabels_of_notMem union_regridMember)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {l m : ℕ}

section Labelled

variable {e n : ℕ} {K K' : Fin (e + n) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane e n)}

/-- **The family of a labelled tangle cut down to smaller boxes is cut down member by member.** -/
theorem simplexMembers_cutDown (σ : LabelledSimplex (r := 0) (pathStart π) K l)
    (J : ∀ i, IntSimplex (K' i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj 0 (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) (s : ExtSimplex l) :
    simplexMembers (σ.cutDown J hJ hcut) s =
      regridLabels (fun i j ↦ (J i).a j s) (fun i j ↦ (J i).b j s) (simplexMembers σ s) := by
  have hu : ∀ y, y ∈ (simplexMembers (σ.cutDown J hJ hcut) s).base.union ↔
      y ∈ (simplexMembers σ s).base.union ∧
        y ∈ timesInside (fun i j ↦ (J i).a j s) (fun i j ↦ (J i).b j s) := fun y ↦
    ⟨fun h ↦ ⟨mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
        (mem_union_stableTuple.1 h).2.1⟩, (mem_union_stableTuple.1 h).2.2⟩,
      fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h.1).1,
        (mem_union_stableTuple.1 h.1).2, h.2⟩⟩
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun y ↦ ?_))
    (funext fun y ↦ ?_)
  · have h : ∀ μ : FamilyMember (e + n) 1 K', y ∈ μ.part β ↔ y ∈ μ.union := fun μ ↦
      ⟨fun h ↦ mem_iUnion.2 ⟨β, h⟩, fun h ↦ by
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
        rwa [Subsingleton.elim β γ]⟩
    refine (h _).trans ((hu y).trans ?_)
    refine Iff.trans ?_ (h (regridMember (fun i j ↦ (J i).a j s) (fun i j ↦ (J i).b j s)
      (simplexMembers σ s).base)).symm
    rw [union_regridMember]
    rfl
  by_cases hy : y ∈ (simplexMembers (σ.cutDown J hJ hcut) s).base.union
  · have hy' := (hu y).1 hy
    rw [label_simplexMembers_of_mem _ hy, label_regridLabels_of_mem _ hy'.2,
      label_simplexMembers_of_mem σ hy'.1]
    rfl
  · rw [label_simplexMembers_of_notMem _ hy]
    by_cases ht : y ∈ timesInside (fun i j ↦ (J i).a j s) (fun i j ↦ (J i).b j s)
    · rw [label_regridLabels_of_mem _ ht,
        label_simplexMembers_of_notMem σ fun h ↦ hy ((hu y).2 ⟨h, ht⟩)]
    · rw [label_regridLabels_of_notMem _ ht]

end Labelled

variable {k : ℕ} {kk : Fin (k + 1) → ℕ}

section Intervals

variable (I : ∀ i, IntSimplex (kk i) l) (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r)
  (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- The intervals shrunk about their centres by a smooth rate. -/
def trimIntervals (i : Fin (k + 1)) : IntSimplex (kk i) l where
  a j s := trimLo (r s) (fun i j ↦ (I i).a j s) (fun i j ↦ (I i).b j s) i j
  b j s := trimHi (r s) (fun i j ↦ (I i).a j s) (fun i j ↦ (I i).b j s) i j
  smooth_a j := by
    have hc := ExtSimplex.isSmooth_const (F := ℝ) (l := l)
    simpa only [trimLo, div_eq_mul_inv] using
      ((((hc 1).add hr).mul (hc 2⁻¹)).mul ((I i).smooth_a j)).add
        ((((hc 1).sub hr).mul (hc 2⁻¹)).mul ((I i).smooth_b j))
  smooth_b j := by
    have hc := ExtSimplex.isSmooth_const (F := ℝ) (l := l)
    simpa only [trimHi, div_eq_mul_inv] using
      ((((hc 1).sub hr).mul (hc 2⁻¹)).mul ((I i).smooth_a j)).add
        ((((hc 1).add hr).mul (hc 2⁻¹)).mul ((I i).smooth_b j))
  lt j s := trimLo_lt_trimHi (hr' s).1 ((I i).lt j s)
  a_mono j j' h s := monotone_trimLo (lo := fun i j ↦ (I i).a j s) (hi := fun i j ↦ (I i).b j s)
    (hr' s) (fun _ _ h' ↦ (I i).a_mono _ _ h' s) (fun _ _ h' ↦ (I i).b_mono _ _ h' s) h
  b_mono j j' h s := monotone_trimHi (lo := fun i j ↦ (I i).a j s) (hi := fun i j ↦ (I i).b j s)
    (hr' s) (fun _ _ h' ↦ (I i).a_mono _ _ h' s) (fun _ _ h' ↦ (I i).b_mono _ _ h' s) h

/-- The shrunk boxes lie in the boxes. -/
theorem boxFamily_trimIntervals_subset :
    boxFamily (trimIntervals I r hr hr') ⊆ boxFamily I := fun q hq i ↦
  ⟨(le_trimLo (lo := fun i j ↦ (I i).a j q.2) (hi := fun i j ↦ (I i).b j q.2) (hr' q.2).2
      ((I i).lt 0 q.2).le).trans_lt (hq i).1,
    (hq i).2.trans_le (trimHi_le (lo := fun i j ↦ (I i).a j q.2) (hi := fun i j ↦ (I i).b j q.2)
      (hr' q.2).2 ((I i).lt _ q.2).le)⟩

end Intervals

variable (σ : MarkedSimplex kk l) (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r)
  (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- **The trimmed marked family**: the intervals shrunk by the rate, the members cut down. -/
def trimSimplex : MarkedSimplex kk l :=
  MarkedSimplex.ofLabelled (σ.toLabelled.cutDown (trimIntervals σ.I r hr hr')
    (boxFamily_trimIntervals_subset σ.I r hr hr') fun i j x hx _ h₁ h₂ ↦
      σ.cut_submersive i j x hx
        ((le_trimLo (lo := fun i j ↦ (σ.I i).a j x.2.2) (hi := fun i j ↦ (σ.I i).b j x.2.2)
          (hr' x.2.2).2 ((σ.I i).lt j x.2.2).le).trans h₁)
        (h₂.trans (trimHi_le (lo := fun i j ↦ (σ.I i).a j x.2.2)
          (hi := fun i j ↦ (σ.I i).b j x.2.2) (hr' x.2.2).2 ((σ.I i).lt j x.2.2).le)))

/-- Labels give back the marked family. -/
theorem toLabelled_ofLabelled
    (ρ : LabelledSimplex (r := 0) (e := k) (n := 1) (pathStart (markPlane k)) kk l) :
    (MarkedSimplex.ofLabelled ρ).toLabelled = ρ :=
  LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl

/-- The members of the trimmed family, in the model of labelled members. -/
theorem simplexMembers_trimSimplex_eq :
    simplexMembers (n := 1) (trimSimplex σ r hr hr').toLabelled = fun s ↦
      (Labels.labelModel (markPlane k)).trimMember (r s) (simplexMembers σ.toLabelled s) := by
  funext s
  unfold trimSimplex
  rw [toLabelled_ofLabelled]
  exact simplexMembers_cutDown σ.toLabelled _ _ _ s

/-- **The trimmed family is trimmed member by member.** -/
theorem simplexMembers_trimSimplex (G : MarkCondition k 1 (Fin (k + 1) → ℝ)) :
    simplexMembers (n := 1) (trimSimplex σ r hr hr').toLabelled = fun s ↦
      (markedCutModel G (baseMap 0 k 1)).trimMember (r s) (simplexMembers σ.toLabelled s) :=
  simplexMembers_trimSimplex_eq σ r hr hr'

/-- Marked families with the same members are equal. -/
theorem eq_of_simplexMembers_eq {σ τ : MarkedSimplex kk l}
    (h : simplexMembers (n := 1) σ.toLabelled = simplexMembers (n := 1) τ.toLabelled) : σ = τ := by
  have e : ∀ ρ : MarkedSimplex kk l, MarkedSimplex.ofLabelled ρ.toLabelled = ρ := fun ρ ↦
    MarkedSimplex.ext_mark (TangSimplex.ext_framing rfl fun _ _ _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  rw [← e σ, ← e τ, simplexMembers_injective h]

/-- **Trimming commutes with pulling back.** -/
theorem trimSimplex_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (trimSimplex σ r hr hr').spatial f =
      trimSimplex (σ.spatial f) (r ∘ ExtSimplex.map f) (hr.comp_map f) fun _ ↦ hr' _ := by
  have e : ∀ ρ : MarkedSimplex kk l,
      simplexMembers (n := 1) (ρ.spatial f).toLabelled =
        simplexMembers (n := 1) ρ.toLabelled ∘ ExtSimplex.map f := fun ρ ↦
    (congrArg (simplexMembers (n := 1)) (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl :
      (ρ.spatial f).toLabelled = ρ.toLabelled.spatial f)).trans (simplexMembers_spatial f _)
  refine eq_of_simplexMembers_eq ?_
  rw [e, simplexMembers_trimSimplex_eq, simplexMembers_trimSimplex_eq, e]
  rfl

/-- The rate one changes nothing. -/
theorem trimSimplex_of_forall_eq_one (h1 : ∀ s, r s = 1) : trimSimplex σ r hr hr' = σ := by
  refine eq_of_simplexMembers_eq ?_
  rw [simplexMembers_trimSimplex_eq]
  funext s
  refine Eq.trans ?_ ((Labels.labelModel (markPlane k)).regrid_self
    (isTangFamily_simplexMembers σ.toLabelled) s)
  rw [h1 s]
  change regridLabels _ _ _ = regridLabels _ _ _
  congr 1 <;> funext i j <;> simp [trimLo, trimHi]

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}

/-- The rate of trimming at the values at the vertices: one at zero, one half at one. -/
theorem half_le_rampRate (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    (1 / 2 : ℝ) ≤ rampRate w (fun _ ↦ 1 / 2) s ∧
      rampRate w (fun _ ↦ 1 / 2) s ∈ Ioc (0 : ℝ) 1 :=
  ⟨by
    have := Real.smoothTransition.le_one (ExtSimplex.affine w s)
    simp only [rampRate]
    linarith,
    Higher.rampRate_mem w ⟨by norm_num, by norm_num⟩⟩

/-- The operation of trimming at the values at the vertices. -/
def trimAt (L : SimplexCategoryᵒᵖ) (c : Fin (L.unop.len + 1) → ℝ)
    (x : ((Marked k).obj K).obj L) : ((Marked k).obj K).obj L :=
  trimSimplex x (rampRate c fun _ ↦ 1 / 2) (isSmooth_rampRate c (ExtSimplex.isSmooth_const _))
    fun s ↦ (half_le_rampRate c s).2

/-- Trimming at the values at the vertices is natural. -/
theorem map_trimAt {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (c : Fin (L.unop.len + 1) → ℝ)
    (x : ((Marked k).obj K).obj L) :
    ((Marked k).obj K).map φ (trimAt L c x) =
      trimAt L' (c ∘ φ.unop.toOrderHom) (((Marked k).obj K).map φ x) := by
  refine (trimSimplex_spatial x (rampRate c fun _ ↦ 1 / 2) _ _ φ.unop.toOrderHom).trans ?_
  unfold trimAt
  congr 1
  funext s
  exact rampRate_map φ.unop.toOrderHom c (fun _ ↦ (1 / 2 : ℝ)) s

/-- **A subcomplex kept by trimming includes by a weak equivalence in one which halving sends
into it.** -/
theorem isWeakEquivalence_homOfLE_of_trim {A A' : ((Marked k).obj K).Subcomplex} (hAA' : A ≤ A')
    (hA : ∀ (L : SimplexCategoryᵒᵖ) (x : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len)
      (r : ExtSimplex L.unop.len → ℝ) (hr : ExtSimplex.IsSmooth r)
      (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1),
      (∀ s, 1 / 2 ≤ r s) → x ∈ A.obj L → trimSimplex x r hr hr' ∈ A.obj L)
    (hA' : ∀ (L : SimplexCategoryᵒᵖ) (x : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len)
      (r : ExtSimplex L.unop.len → ℝ) (hr : ExtSimplex.IsSmooth r)
      (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1),
      (∀ s, 1 / 2 ≤ r s) → x ∈ A'.obj L → trimSimplex x r hr hr' ∈ A'.obj L)
    (hhalf : ∀ (L : SimplexCategoryᵒᵖ) (x : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len)
      (r : ExtSimplex L.unop.len → ℝ) (hr : ExtSimplex.IsSmooth r)
      (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1),
      (∀ s, r s = 1 / 2) → x ∈ A'.obj L → trimSimplex x r hr hr' ∈ A.obj L) :
    HigherCat.IsWeakEquivalence (Subfunctor.homOfLe hAA') := by
  let halveTo : A'.toSSet ⟶ A.toSSet :=
    { app := fun L ↦ TypeCat.ofHom fun x ↦ ⟨trimAt L (fun _ ↦ 1) x.1,
        hhalf L x.1 _ _ _ (fun s ↦ rampRate_one _ s) x.2⟩
      naturality := fun L L' φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (map_trimAt φ (fun _ ↦ 1) x.1).symm }
  have key : ∀ (B : ((Marked k).obj K).Subcomplex)
      (hB : ∀ (L : SimplexCategoryᵒᵖ) (c : Fin (L.unop.len + 1) → ℝ) (x : B.toSSet.obj L),
        trimAt L c x.1 ∈ B.obj L) (f : B.toSSet ⟶ B.toSSet),
      (∀ L x, (f.app L x).1 = trimAt L (fun _ ↦ 1) x.1) →
        HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk (𝟙 B.toSSet) := fun B hB f hf ↦
    (mk_eq_of_vertexValues (f₀ := 𝟙 B.toSSet) (f₁ := f) (fun L c x ↦ ⟨trimAt L c x.1, hB L c x⟩)
      (fun φ c x ↦ Subtype.ext (map_trimAt φ c x.1))
      (fun L x ↦ Subtype.ext (trimSimplex_of_forall_eq_one _ _ _ _ fun s ↦ rampRate_zero _ s))
      fun L x ↦ Subtype.ext (hf L x).symm).symm
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ halveTo
    (key A (fun L c x ↦ hA L x.1 _ _ _ (fun s ↦ (half_le_rampRate c s).1) x.2) _ fun _ _ ↦ rfl)
    (key A' (fun L c x ↦ hA' L x.1 _ _ _ (fun s ↦ (half_le_rampRate c s).1) x.2) _ fun _ _ ↦ rfl)

end TangleGeneral.Generation
