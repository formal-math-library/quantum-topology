import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData

/-!
# The factors of the forms at the start of dual moves

While the rows of a move of dual framings run, the second derivatives of its profiles are small
against a large factor of the form at the start.  The second derivatives allowed over the form
without the factor are open in the parameter and the time together: they are those of the family
over one more vertex whose last barycentric coordinate is the time.  So the factors with which all
second derivatives up to a natural bound are allowed at all times are margins closed upwards.

## Main definitions

* `TangleGeneral.Higher.DualEnds.unitFactor`: the ends without the factors.
* `TangleGeneral.Higher.splitLast`: a parameter and a time as a parameter with one more vertex.
* `TangleGeneral.Higher.dualBoundSet`: the allowed second derivatives at all times.
* `TangleGeneral.Higher.dualMargins`: **the factors.**

## Main results

* `TangleGeneral.Higher.mem_boundSet_of_dualMargins`: **with them the second derivatives are
  allowed.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type*} [Fintype ι]
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- The ends with the factor one at both ends, which do not read the factors: so margins over them
can be chosen before the factors. -/
def DualEnds.unitFactor (D : DualEnds k n i l) : DualEnds k n i l :=
  { D with
    startFactor := fun _ ↦ 1
    endFactor := fun _ ↦ 1 }

/-- They keep the hypotheses. -/
theorem IsDualEnds.unitFactor {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) :
    IsDualEnds R₀ a₀ D.unitFactor :=
  { h with
    contDiff_startFactor := contDiff_const
    startFactor_pos := fun _ ↦ one_pos
    contDiff_endFactor := contDiff_const
    endFactor_pos := fun _ ↦ one_pos }

/-- The map which takes the new last vertex to the last one. -/
def mergeLast (l : ℕ) (a : Fin (l + 2)) : Fin (l + 1) :=
  ⟨min (a : ℕ) l, by omega⟩

/-- The degeneracy at the last vertex. -/
def splitVertex (L : SimplexCategoryᵒᵖ) : L ⟶ op (SimplexCategory.mk (L.unop.len + 1)) :=
  (show SimplexCategory.mk (L.unop.len + 1) ⟶ L.unop from
    SimplexCategory.Hom.mk ⟨mergeLast L.unop.len, fun a b hab ↦ by
      simp only [mergeLast, Fin.mk_le_mk]
      exact min_le_min_right _ hab⟩).op

/-- A parameter and a time as a parameter with one more vertex, whose coordinate is the time. -/
def splitLast (s : ExtSimplex l) (τ : ℝ) : ExtSimplex (l + 1) :=
  ⟨Fin.snoc (fun a ↦ s.1 a - if a = Fin.last l then τ else 0) τ, by
    show ∑ a, _ = (1 : ℝ)
    simp [Fin.sum_univ_castSucc (n := l + 1), Finset.sum_sub_distrib, s.2]⟩

/-- It lies over the parameter. -/
theorem map_splitLast (s : ExtSimplex l) (τ : ℝ) :
    ExtSimplex.map (mergeLast l) (splitLast s τ) = s := by
  refine ExtSimplex.ext (funext fun b ↦ ?_)
  rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply, Finset.sum_filter,
    Fin.sum_univ_castSucc (n := l + 1)]
  have h₁ : ∀ a : Fin (l + 1), mergeLast l a.castSucc = a := fun a ↦
    Fin.ext (by simp [mergeLast]; omega)
  have h₂ : mergeLast l (Fin.last (l + 1)) = Fin.last l := Fin.ext (by simp [mergeLast])
  simp only [h₁, h₂, splitLast, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rcases eq_or_ne b (Fin.last l) with rfl | hb <;> simp [*, Ne.symm]

/-- The last coordinate is the time. -/
theorem splitLast_last (s : ExtSimplex l) (τ : ℝ) : (splitLast s τ).1 (Fin.last (l + 1)) = τ :=
  by simp [splitLast]

/-- It is continuous. -/
theorem continuous_splitLast : Continuous fun q : ExtSimplex l × ℝ ↦ splitLast q.1 q.2 := by
  refine (continuous_pi fun a ↦ ?_).subtype_mk _
  induction a using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast a =>
    simp only [Fin.snoc_castSucc]
    exact ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).sub
      (by split_ifs <;> fun_prop)

variable {X : SSet.{0}} (ax : Fin (k + n)) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (R₀ a₀)
  (E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k n i L.unop.len)
  (ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → ℝ → Fin (n + 1) → Fin (k + n) → ℝ)

/-- **The second derivatives allowed at a parameter and a time** over the forms without the factor
at the start, for unweighted coordinates and covectors at the times. -/
def dualBoundSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    Set ((ExtSimplex L.unop.len × ℝ) × ℝ) :=
  {q | (q.1.1, q.2) ∈ ((E x).unitFactor.fieldsAt (fun _ ↦ q.1.2) R₀ a₀).frame.boundSet ax g
    (fun s ↦ ℓ x s q.1.2) fun _ ↦ 0}

variable {ax g R₀ a₀}
  (hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E x))
  (hℓ : ∀ ⦃L⦄ (x : X.obj L), Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ ℓ x q.1 q.2)
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (E (X.map f x)).fixed s.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      ℓ (X.map f x) s = ℓ x (ExtSimplex.map f.unop.toOrderHom s))

omit hE hℓ hmap in
/-- Equal data at two parameters and equal times there allow the same. -/
theorem mem_dualBoundSet_iff {L L' : SimplexCategoryᵒᵖ} {x : X.obj L} {x' : X.obj L'}
    {τ : (Fin (L'.unop.len + 1) → ℝ) → ℝ} {s : ExtSimplex L'.unop.len} {s₀ : ExtSimplex L.unop.len}
    {τ₀ : ℝ} (c : ℝ) (hx : (E x').fixed s.1 = (E x).fixed s₀.1) (hτ : τ s.1 = τ₀)
    (hx' : ℓ x' s = ℓ x s₀) :
    (s, c) ∈ ((E x').unitFactor.fieldsAt τ R₀ a₀).frame.boundSet ax g
        (fun s ↦ ℓ x' s (τ s.1)) (fun _ ↦ 0) ↔
      ((s₀, τ₀), c) ∈ dualBoundSet R₀ a₀ ax g E ℓ x := by
  subst hτ
  simp only [dualBoundSet, mem_ofPred_eq]
  refine StraightFrame.mem_boundSet_congr c ?_ ?_ ?_
  · exact DualEnds.fieldsAt_congr (E x').unitFactor τ R₀ a₀ (D' := (E x).unitFactor)
      (τ' := fun _ ↦ τ s.1) (congrArg DualEnds.unitFactor hx) rfl
  · exact congrFun hx' _
  · rfl

include hmap in
/-- **It is natural.** -/
theorem mem_dualBoundSet_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) (τ c : ℝ) :
    ((s, τ), c) ∈ dualBoundSet R₀ a₀ ax g E ℓ (X.map f x) ↔
      ((ExtSimplex.map f.unop.toOrderHom s, τ), c) ∈ dualBoundSet R₀ a₀ ax g E ℓ x :=
  mem_dualBoundSet_iff E ℓ (τ := fun _ ↦ τ) c (hmap f x s).1 rfl (hmap f x s).2

include hE hℓ hmap in
/-- **It is open.** -/
theorem isOpen_dualBoundSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    IsOpen (dualBoundSet R₀ a₀ ax g E ℓ x) := by
  set x' := X.map (splitVertex L) x
  set τ : (Fin (L.unop.len + 2) → ℝ) → ℝ := fun u ↦ u (Fin.last _)
  have hO : IsOpen (((E x').unitFactor.fieldsAt τ R₀ a₀).frame.boundSet ax g
      (fun s ↦ ℓ x' s (τ s.1)) fun _ ↦ 0) :=
    (((hE x').unitFactor.isDualFields_fieldsAt τ
      (contDiff_apply ℝ ℝ _)).isStraightFrame_frame).isOpen_boundSet
        ((hℓ x').comp (continuous_id.prodMk
          ((continuous_apply _).comp continuous_subtype_val))) continuous_const
  have hpre := hO.preimage (f := fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦
    (splitLast q.1.1 q.1.2, q.2)) ((continuous_splitLast.comp continuous_fst).prodMk continuous_snd)
  convert hpre using 1
  ext ⟨⟨s, τ₀⟩, c⟩
  have h := hmap (splitVertex L) x (splitLast s τ₀)
  have hs : ExtSimplex.map (splitVertex L).unop.toOrderHom (splitLast s τ₀) = s :=
    map_splitLast _ _
  rw [hs] at h
  exact (mem_dualBoundSet_iff E ℓ c h.1 (splitLast_last s τ₀) h.2).symm

variable (hzero : ∀ ⦃L⦄ (x : X.obj L) s, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet R₀ a₀ ax g E ℓ x)
  (b : NaturalFunction X)

/-- **The factors at the start**: over them the second derivatives up to the bound are allowed at
all times. -/
def dualMargins : SmoothMargins X ℝ :=
  flatEnoughMargins (fun _ x ↦ dualBoundSet R₀ a₀ ax g E ℓ x)
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
    ⟨fun _ _ ↦ ContinuousMap.const _ 1, fun _ _ _ _ _ ↦ rfl⟩ b
    (fun _ x ↦ isOpen_dualBoundSet E ℓ hE hℓ hmap x)
    (fun _ _ f x s τ c ↦ mem_dualBoundSet_map E ℓ hmap f x s τ c)
    fun _ x s τ hτ ↦ hzero x s τ (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hτ)

/-- They are closed upwards. -/
theorem isUpperSet_dualMargins {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (dualMargins E ℓ hE hℓ hmap hzero b).Allows x s Λ} :=
  isUpperSet_flatEnoughMargins _ _ _ _ _ _ _ x s

/-- **With them the second derivatives up to the bound are allowed** over the factor, at each time
of the move. -/
theorem mem_boundSet_of_dualMargins {L : SimplexCategoryᵒᵖ} {x : X.obj L}
    {s : ExtSimplex L.unop.len} {Λ c : ℝ}
    (hΛ : (dualMargins E ℓ hE hℓ hmap hzero b).Allows x s Λ) (hc : |c| ≤ b.value x s)
    {τ : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hτ : τ s.1 ∈ Icc (0 : ℝ) 1) :
    (s, c / (1 + Λ)) ∈ ((E x).unitFactor.fieldsAt τ R₀ a₀).frame.boundSet ax g
      (fun s ↦ ℓ x s (τ s.1)) fun _ ↦ 0 := by
  refine (mem_dualBoundSet_iff E ℓ (x := x) _ rfl rfl rfl).2 ?_
  rcases (abs_nonneg c).trans hc |>.eq_or_lt with e | e
  · simpa [abs_nonpos_iff.1 (hc.trans e.ge)] using hzero x s _ hτ
  · have := hΛ.2 (τ s.1) (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hτ) (c / b.value x s)
      ⟨by rw [le_div_iff₀ e]; linarith [neg_abs_le c], by rw [div_le_one e]; exact le_of_abs_le hc⟩
    simpa [div_mul_cancel₀ _ e.ne'] using this

end TangleGeneral.Higher
