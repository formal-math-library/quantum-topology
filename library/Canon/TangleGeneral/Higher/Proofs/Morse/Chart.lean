import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseForms
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred

/-!
# Aligned Morse charts and patches

A chart of the members of a family over an open set of parameters is a parametrisation of these
members by an open set of coordinates and parameters, smooth along the fibres.  It is an aligned
Morse chart of index `j` when the last time is the restriction of a function on all coordinates
whose Hessians are negative on the first `j` coordinates and positive on the others, and, below
the top index, the first `j` coordinates are the last `j` horizontal coordinates of the points.
So a member with a chart has at most one horizontal point.  A member has a patch on a set when
its part in an open set around its points there has a chart.  The marked tangles with one new
point in each member and a patch on the box between the centres of its outer intervals form a
centred step.

## Main definitions

* `TangleGeneral.Higher.IsMorseChart j T S dom φ F`: an aligned Morse chart over `S`.
* `TangleGeneral.Higher.HasMorsePatchOn j T B`: a patch of one member on a set.
* `TangleGeneral.Higher.centredBox lo hi`: the box between the centres of the outer intervals.
* `TangleGeneral.Higher.morseChartSub π G G₀ j`: the class of the step.

## Main results

* `TangleGeneral.Higher.IsMorseChart.pullback`, `IsMorseChart.inter`.
* `TangleGeneral.Higher.isCentredStep_morseChartSub`: the centred step.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral.Generation (morseForms)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- **An aligned Morse chart of index `j`** of the members over an open set of parameters. -/
structure IsMorseChart (j : ℕ) (T : Set ((Fin (k + (n + 1)) → ℝ) × P)) (S : Set P)
    (dom : Set ((Fin (n + 1) → ℝ) × P))
    (φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × P → ℝ) : Prop where
  /-- The set of parameters is open. -/
  isOpen_params : IsOpen S
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- It lies over the parameters. -/
  snd_mem : ∀ q ∈ dom, q.2 ∈ S
  /-- The parametrisation is smooth along the fibres. -/
  smooth : IsSmoothAlongFibres φ dom
  /-- It is an immersion of each member. -/
  injective_fibreDeriv : ∀ q ∈ dom, Function.Injective (fibreDeriv φ q)
  /-- It is injective on each member. -/
  injOn : InjOn (fun q ↦ (φ q, q.2)) dom
  /-- Its values are the points of the members. -/
  mem_iff : ∀ y, ∀ s ∈ S, (y, s) ∈ T ↔ ∃ p, (p, s) ∈ dom ∧ φ (p, s) = y
  /-- The height is smooth along the fibres on all coordinates. -/
  smooth_height : IsSmoothAlongFibres F univ
  /-- Its Hessians are negative on the first `j` coordinates and positive on the others. -/
  mem_morseForms : ∀ q, fibreDeriv (fibreDeriv F) q ∈ morseForms j
  /-- It gives the last time. -/
  last_eq : ∀ q ∈ dom, φ q (Fin.last (k + n)) = F q
  /-- Below the top index the first coordinates are the last horizontal ones. -/
  row_eq : ∀ q ∈ dom, ∀ (_ : j ≤ n) (i : Fin j),
    φ q ⟨k + n - j + i, by omega⟩ = q.1 ⟨i, by omega⟩

namespace IsMorseChart

variable {T : Set ((Fin (k + (n + 1)) → ℝ) × P)} {S : Set P}
  {dom : Set ((Fin (n + 1) → ℝ) × P)} {φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × P → ℝ} (h : IsMorseChart j T S dom φ F)
include h

/-- Charts pull back along continuous maps of parameters. -/
theorem pullback {u : P' → P} (hu : Continuous u) :
    IsMorseChart j ((fun q ↦ (q.1, u q.2)) ⁻¹' T) (u ⁻¹' S) ((fun q ↦ (q.1, u q.2)) ⁻¹' dom)
      (fun q ↦ φ (q.1, u q.2)) (fun q ↦ F (q.1, u q.2)) where
  isOpen_params := h.isOpen_params.preimage hu
  isOpen := h.isOpen.preimage (continuous_fst.prodMk (hu.comp continuous_snd))
  snd_mem _ hq := h.snd_mem _ hq
  smooth := h.smooth.pullback hu
  injective_fibreDeriv _ hq := h.injective_fibreDeriv _ hq
  injOn q hq q' hq' he := by
    obtain ⟨hφ, hs⟩ := Prod.mk.inj he
    have := h.injOn hq hq' (Prod.ext hφ (congrArg u hs))
    exact Prod.ext (Prod.mk.inj this).1 hs
  mem_iff y s hs := h.mem_iff y (u s) hs
  smooth_height := (h.smooth_height.pullback hu).mono fun _ _ ↦ mem_univ _
  mem_morseForms q := h.mem_morseForms (q.1, u q.2)
  last_eq _ hq := h.last_eq _ hq
  row_eq _ hq := h.row_eq _ hq

/-- Charts restrict to open sets of points and parameters. -/
theorem inter {W : Set ((Fin (k + (n + 1)) → ℝ) × P)} (hW : IsOpen W) :
    IsMorseChart j (T ∩ W) S (dom ∩ (fun q ↦ (φ q, q.2)) ⁻¹' W) φ F where
  isOpen_params := h.isOpen_params
  isOpen := (h.smooth.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage h.isOpen hW
  snd_mem _ hq := h.snd_mem _ hq.1
  smooth := h.smooth.mono inter_subset_left
  injective_fibreDeriv _ hq := h.injective_fibreDeriv _ hq.1
  injOn := h.injOn.mono inter_subset_left
  mem_iff y s hs := by
    refine ⟨fun ⟨hy, hyW⟩ ↦ ?_, fun ⟨p, hp, he⟩ ↦ ⟨(h.mem_iff y s hs).2 ⟨p, hp.1, he⟩, ?_⟩⟩
    · obtain ⟨p, hp, rfl⟩ := (h.mem_iff y s hs).1 hy
      exact ⟨p, ⟨hp, hyW⟩, rfl⟩
    · subst he
      exact hp.2
  smooth_height := h.smooth_height
  mem_morseForms := h.mem_morseForms
  last_eq _ hq := h.last_eq _ hq.1
  row_eq _ hq := h.row_eq _ hq.1

/-- At each parameter the height is a saddle function of the coordinates. -/
theorem isCoordSaddle (s : P) : CobordismGeneral.IsCoordSaddle (fun p ↦ F (p, s)) j :=
  CobordismGeneral.Generation.isCoordSaddle_of_morseForms
    (contDiff_iff_contDiffAt.2 fun p ↦
      (h.smooth_height.1 (p, s) trivial).of_le (WithTop.coe_le_coe.2 le_top))
    fun p ↦ h.mem_morseForms (p, s)

/-- **At most one critical point of the height** at each parameter. -/
theorem eq_of_critical (hj : j ≤ n + 1) (s : P) {p p' : Fin (n + 1) → ℝ}
    (hp : fderiv ℝ (fun x ↦ F (x, s)) p = 0) (hp' : fderiv ℝ (fun x ↦ F (x, s)) p' = 0) :
    p' = p :=
  (h.isCoordSaddle s).eq_of_critical hj hp hp'

end IsMorseChart

/-- The centred box of the intervals with given ends: from the centre of the first to that of
the last in every time. -/
def centredBox {d : ℕ} {K : Fin d → ℕ} (lo hi : ∀ i, Fin (K i + 1) → ℝ) : Set (Fin d → ℝ) :=
  univ.pi fun i ↦ Icc ((lo i 0 + hi i 0) / 2) ((lo i (Fin.last _) + hi i (Fin.last _)) / 2)

/-- Selected intervals have smaller centred boxes. -/
theorem centredBox_comp_subset {d : ℕ} {K K' : Fin d → ℕ} {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (hlo : ∀ i, Monotone (lo i)) (hhi : ∀ i, Monotone (hi i))
    (g : ∀ i, Fin (K' i + 1) → Fin (K i + 1)) :
    centredBox (fun i ↦ lo i ∘ g i) (fun i ↦ hi i ∘ g i) ⊆ centredBox lo hi := by
  refine pi_mono fun i _ ↦ Icc_subset_Icc ?_ ?_
  · exact div_le_div_of_nonneg_right
      (add_le_add (hlo i (Fin.zero_le _)) (hhi i (Fin.zero_le _))) zero_le_two
  · exact div_le_div_of_nonneg_right
      (add_le_add (hlo i (Fin.le_last _)) (hhi i (Fin.le_last _))) zero_le_two

/-- A member has an aligned Morse patch of index `j` on a set: a chart of its part in an open set
which holds the points of the member in the set. -/
def HasMorsePatchOn (j : ℕ) (T B : Set (Fin (k + (n + 1)) → ℝ)) : Prop :=
  ∃ W dom φ F, IsOpen W ∧ T ∩ B ⊆ W ∧
    IsMorseChart (P := Unit) j (Prod.fst ⁻¹' (T ∩ W)) univ dom φ F

namespace HasMorsePatchOn

variable {T B B' W : Set (Fin (k + (n + 1)) → ℝ)} (h : HasMorsePatchOn j T B)
include h

/-- A patch on a set is one on each smaller set. -/
theorem anti (hB : B' ⊆ B) : HasMorsePatchOn j T B' :=
  let ⟨W, dom, φ, F, hW, hTB, hc⟩ := h
  ⟨W, dom, φ, F, hW, (inter_subset_inter_right T hB).trans hTB, hc⟩

/-- Patches restrict to open sets. -/
theorem inter (hW : IsOpen W) : HasMorsePatchOn j (T ∩ W) B := by
  obtain ⟨U, dom, φ, F, hU, hTB, hc⟩ := h
  refine ⟨U, dom ∩ (fun q ↦ (φ q, q.2)) ⁻¹' (Prod.fst ⁻¹' W), φ, F, hU,
    fun y hy ↦ hTB ⟨hy.1.1, hy.2⟩, ?_⟩
  rw [inter_right_comm, preimage_inter]
  exact hc.inter (hW.preimage continuous_fst)

end HasMorsePatchOn

/-- A chart of the members of a family gives a patch on each set at each of its parameters. -/
theorem IsMorseChart.hasMorsePatchOn {T : Set ((Fin (k + (n + 1)) → ℝ) × P)} {S : Set P}
    {dom : Set ((Fin (n + 1) → ℝ) × P)} {φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × P → ℝ} (h : IsMorseChart j T S dom φ F) {s : P} (hs : s ∈ S)
    (B : Set (Fin (k + (n + 1)) → ℝ)) : HasMorsePatchOn j {y | (y, s) ∈ T} B := by
  refine ⟨univ, (fun q : (Fin (n + 1) → ℝ) × Unit ↦ (q.1, s)) ⁻¹' dom,
    fun q ↦ φ (q.1, s), fun q ↦ F (q.1, s), isOpen_univ, subset_univ _, ?_⟩
  convert h.pullback (continuous_const (y := s) : Continuous fun _ : Unit ↦ s) using 1
  · ext ⟨y, u⟩
    exact and_iff_left trivial
  · exact (preimage_const_of_mem hs).symm

/-- The members of a family without heights, in the times alone. -/
def timesSlice (M : Set (Total 0 (k + (n + 1)) l)) (s : ExtSimplex l) :
    Set (Fin (k + (n + 1)) → ℝ) :=
  (fun y ↦ ((0 : Fin 0 → ℝ), y, s)) ⁻¹' M

variable {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V}

/-- Each member of a marked tangle has an aligned Morse patch on the centred box. -/
def HasMorseCharts (j : ℕ) {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((markedTangles π V).obj K).obj L) : Prop :=
  ∀ s, HasMorsePatchOn j
    (timesSlice (LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)).M s)
    (centredBox (fun i a ↦ ((LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)).I i).a a s)
      fun i a ↦ ((LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)).I i).b a s)

/-- Patches pass to faces and to selected intervals. -/
theorem isCentreCondition_hasMorseCharts (j : ℕ) :
    (newMarking π G₀).IsCentreCondition fun {_ _} z ↦ HasMorseCharts j z where
  map f _ _ h s := h (ExtSimplex.map f.unop.toOrderHom s)
  app {_ _} g {L} z _ h _ s := by
    let σ := LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 fun i ↦
      (σ.I i).reindex (g.unop i).toOrderHom
    have ha : Continuous fun y : Fin (k + (n + 1)) → ℝ ↦
        (((0 : Fin 0 → ℝ), y, s.1) : HigherBord.Ambient 0 (k + (n + 1)) L.unop.len) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hmem := ((h s).inter (hWo.preimage ha)).anti (centredBox_comp_subset
      (fun i a b hab ↦ (σ.I i).a_mono a b hab s) (fun i a b hab ↦ (σ.I i).b_mono a b hab s)
      fun i ↦ (g.unop i).toOrderHom)
    refine Eq.subst (motive := fun T ↦ HasMorsePatchOn j T _) ?_ hmem
    ext y
    exact and_congr_right fun _ ↦ hW ((0 : Fin 0 → ℝ), y, s)

variable (π G G₀) in
/-- **The class of the step of Morse points of index `j`**: tangles of `G` which are old, or have
one new point in each member, continuously, and in each member an aligned Morse patch of the
index on the centred box. -/
abbrev morseChartSub (j : ℕ) : Sub (markedTangles π V) :=
  oneNewSub π G (isCentreCondition_hasMorseCharts (G₀ := G₀) j)

/-- **The class is a centred step** over the tangles of the old condition. -/
theorem isCentredStep_morseChartSub (h₀ : IsGoodOffHorizontal π G₀)
    (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (j : ℕ) :
    IsCentredStep (newMarking π G₀) (morseChartSub π G G₀ j) :=
  isCentredStep_oneNewSub h₀ hle _

end TangleGeneral.Higher
