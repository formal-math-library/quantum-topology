import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Centres
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Exists

/-!
# Squeezed new families of the step of Morse points

A new family of the step of Morse points squeezed towards its centres at regular rates is again
one, with the same centres and in the same slot: classes of marks only read a set near the point,
patches restrict to open sets, and the new centred boxes lie in the old ones.  The squeeze pulls
back and changes nothing at the rates one half and one.

## Main definitions

* `TangleGeneral.Higher.IsMorseRate h₀ hle j z R s`: regular rates for a new family.
* `TangleGeneral.Higher.squeezedMorse`: the squeezed new family.

## Main results

* `TangleGeneral.Higher.morseCentre_squeezedMorse`, `slot_squeezedMorse`: centres and slots.
* `TangleGeneral.Higher.map_squeezedMorse`, `squeezedMorse_one`: naturality and rates one.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral.Generation (rowCount kernelSign)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Generation (newPart slotAt)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section CutDown

variable {k n l : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G₀ : MarkCondition k (n + 1) V} {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) K l)
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} (h : IsCentredFamily (d := k + n) σ.toPBordSimplex c)
  {j : ℕ} {ε : ℝ} (R : SqueezeRates l)
  (hR : ∀ s, IsSqueezeRate (d := k + n) σ.toPBordSimplex j ε c R s)

/-- The squeeze keeps the bad values. -/
theorem isBadAt_squeezeRows_iff {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ (squeezeRows σ h R hR).M) :
    IsBadAt G₀ (simplexMembers (squeezeRows σ h R hR) s) (0, y) ↔
      IsBadAt G₀ (simplexMembers σ s) (0, y) := by
  have he := mem_union_simplexMembers (squeezeRows σ h R hR) hy
  have he' := mem_union_simplexMembers σ hy.1
  have hev : ∀ᶠ e in nhds ((0, y) : Canon.Bordism.Ambient (k + (n + 1))),
      e ∈ (simplexMembers (squeezeRows σ h R hR) s).base.union ↔
        e ∈ (simplexMembers σ s).base.union := by
    filter_upwards [((isOpen_setOf_mem_boxFamily 0
      (squeezedTimes (d := k + n) σ.I j c h.smooth R) s).preimage
      (TangleGeneral.Continuous.toEuclid (k + (n + 1))).continuous).mem_nhds
        (mem_union_stableTuple.1 he).2.2] with e he''
    exact ⟨fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
        (mem_union_stableTuple.1 h).2.1⟩,
      fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
        (mem_union_stableTuple.1 h).2, he''⟩⟩
  unfold IsBadAt
  rw [label_simplexMembers_of_mem _ he, label_simplexMembers_of_mem _ he']
  exact forall_congr' fun lab ↦ imp_congr Iff.rfl
    (not_congr ⟨G₀.good_congr hev, G₀.good_congr (hev.mono fun _ ↦ Iff.symm)⟩)

/-- The centred boxes of the squeezed intervals lie in those of the family. -/
theorem centredBox_squeezedTimes_subset {n d : ℕ} {K : Fin (d + 1) → ℕ}
    {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
    (h : IsCentredFamily σ c) (R : SqueezeRates l) (s : ExtSimplex l) :
    centredBox (fun i a ↦ (squeezedTimes σ.I j c h.smooth R i).a a s)
        (fun i a ↦ (squeezedTimes σ.I j c h.smooth R i).b a s) ⊆
      centredBox (fun i a ↦ (σ.I i).a a s) fun i a ↦ (σ.I i).b a s := by
  refine pi_mono fun i _ ↦ ?_
  obtain ⟨h₁, h₂⟩ : c s i ∈ Icc (((σ.I i).a 0 s + (σ.I i).b 0 s) / 2)
      (((σ.I i).a (Fin.last _) s + (σ.I i).b (Fin.last _) s) / 2) :=
    mem_centredBox_of_horizontal σ (h.mem s) (h.horizontal s) i trivial
  obtain ⟨h₃, h₄⟩ := rowRate_mem (j := j) R.last_mem R.rows_mem i s
  simp only [squeezedTimes, shrinkRows_a, shrinkRows_b, trimTimes_a, trimTimes_b]
  refine Icc_subset_Icc ?_ ?_ <;> nlinarith

end CutDown

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} (h₀ : IsGoodOffHorizontal π G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (j : ℕ) (hj : j ≤ n + 1)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m m' : SimplexCategoryᵒᵖ}
  (z : (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
    SSet.{0}).obj m)

/-- The rates at which the squeeze of a new family is regular. -/
abbrev IsMorseRate (R : SqueezeRates m.unop.len) (s : ExtSimplex m.unop.len) : Prop :=
  IsSqueezeRate (d := k + n) (morseStepFamily h₀ hle j z).toPBordSimplex (rowCount n j)
    (kernelSign n j) (morseCentre h₀ hle j z) R s

variable (R : SqueezeRates m.unop.len) (hR : ∀ s, IsMorseRate h₀ hle j z R s)

/-- A new family squeezed at regular rates. -/
def squeezedMorseFamily : LabelledSimplex (r := 0) (pathStart (markProj π V))
    (fun i ↦ (J.unop i).len) m.unop.len :=
  squeezeRows (morseStepFamily h₀ hle j z) (isCentredFamily_morseCentre h₀ hle j z hj) R hR

/-- Its marked points are the centres. -/
theorem isPoint_squeezedMorseFamily_iff (y : Fin (k + (n + 1)) → ℝ)
    (s : ExtSimplex m.unop.len) :
    (newMarking π G₀).IsPoint (K := J) (L := m) (squeezedMorseFamily h₀ hle j hj z R hR) y s ↔
      y = morseCentre h₀ hle j z s := by
  have h := isCentredFamily_morseCentre h₀ hle j z hj
  have hs := isCentredFamily_squeezeRows (morseStepFamily h₀ hle j z) h R hR
  have hp : (newMarking π G₀).IsPoint z.1 (morseCentre h₀ hle j z s) s :=
    (isCentredStep_morseChartSub (π := π) h₀ hle j).isPoint_centre z s
  refine ⟨fun hy ↦ hs.eq_of_horizontal ((0 : Fin 0 → ℝ), y, s) hy.1.1 hy.1.2, ?_⟩
  rintro rfl
  exact ⟨⟨hs.mem s, hs.horizontal s⟩,
    (isBadAt_squeezeRows_iff (morseStepFamily h₀ hle j z) h R hR (hs.mem s)).2 hp.2⟩

/-- Squeezed new families are new families of the step. -/
theorem squeezedMorseFamily_mem :
    (squeezedMorseFamily h₀ hle j hj z R hR : ((markedTangles π V).obj J).obj m) ∈
      (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J).obj m := by
  have h := isCentredFamily_morseCentre h₀ hle j z hj
  have hc : Continuous (morseCentre h₀ hle j z) := IsCentredFamily.continuous (d := k + n) h
  refine ⟨⟨fun s ↦ isMarkedAt_cutDown (n := n + 1) (morseStepFamily h₀ hle j z) _
      (boxFamily_squeezedTimes_subset (d := k + n) h)
      (fun i b x hx hbox h₁ h₂ ↦ (surjectsFrom_squeezedTimes (d := k + n) h hR hx hbox i b h₁
        h₂).isSubmersiveOnAt hx) (z.2.1.1 s),
    Or.inr ⟨⟨_, hc, isPoint_squeezedMorseFamily_iff h₀ hle j hj z R hR⟩, fun s ↦ ?_⟩⟩,
    fun hun ↦ hun (morseCentre h₀ hle j z (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
      ((isPoint_squeezedMorseFamily_iff h₀ hle j hj z R hR _ _).2 rfl)⟩
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0
    (squeezedTimes (d := k + n) (morseStepFamily h₀ hle j z).I (rowCount n j)
      (morseCentre h₀ hle j z) h.smooth R)
  have ha : Continuous fun y : Fin (k + (n + 1)) → ℝ ↦
      (((0 : Fin 0 → ℝ), y, s.1) : HigherBord.Ambient 0 (k + (n + 1)) m.unop.len) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hmem := ((hasMorseCharts_morseFamily h₀ hle j z s).inter (hWo.preimage ha)).anti
    (centredBox_squeezedTimes_subset (d := k + n) (j := rowCount n j) h R s)
  refine Eq.subst (motive := fun T ↦ HasMorsePatchOn j T _) ?_ hmem
  ext y
  exact and_congr_right fun _ ↦ hW ((0 : Fin 0 → ℝ), y, s)

/-- **The squeezed new family.** -/
def squeezedMorse :
    (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
      SSet.{0}).obj m :=
  ⟨squeezedMorseFamily h₀ hle j hj z R hR, squeezedMorseFamily_mem h₀ hle j hj z R hR⟩

/-- **The squeeze keeps the centres.** -/
theorem morseCentre_squeezedMorse :
    morseCentre h₀ hle j (squeezedMorse h₀ hle j hj z R hR) = morseCentre h₀ hle j z :=
  funext fun s ↦ (isPoint_squeezedMorseFamily_iff h₀ hle j hj z R hR _ s).1
    ((isCentredStep_morseChartSub (π := π) h₀ hle j).isPoint_centre
      (squeezedMorse h₀ hle j hj z R hR) s)

/-- **The squeeze keeps the slots.** -/
theorem slot_squeezedMorse :
    (isCentredStep_morseChartSub (π := π) h₀ hle j).slot (squeezedMorse h₀ hle j hj z R hR) =
      (isCentredStep_morseChartSub (π := π) h₀ hle j).slot z := by
  have h := isCentredStep_morseChartSub (π := π) h₀ hle j
  have hσ := isCentredFamily_morseCentre h₀ hle j z hj
  let s : ExtSimplex m.unop.len := ExtSimplex.vertex 0
  refine Subtype.ext ?_
  rw [h.slot_eq _ (h.isPoint_centre _ s), h.slot_eq _ (h.isPoint_centre z s),
    show h.centre (squeezedMorse h₀ hle j hj z R hR) s = morseCentre h₀ hle j z s from
      congrFun (morseCentre_squeezedMorse h₀ hle j hj z R hR) s]
  refine funext fun i ↦ congrArg (fun o : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (Generation.two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)) i).len + 1)).comp o))
      (OrderHom.ext _ _ (funext fun a ↦ ?_))
  exact if_congr (squeezedTimes_b_lt_iff (d := k + n) (rowCount n j) hσ.smooth R
    (IsCentredFamily.notMem_interval (d := k + n) hσ s i a)) rfl rfl

/-- The centres pull back. -/
theorem morseCentre_map (f : m ⟶ m') :
    morseCentre h₀ hle j
        ((newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
          SSet.{0}).map f z) =
      morseCentre h₀ hle j z ∘ ExtSimplex.map f.unop.toOrderHom := funext fun s ↦
  ((isCentredStep_morseChartSub (π := π) h₀ hle j).isPoint_iff_centre z _ _).1
    (((newMarking π G₀).isPoint_map f z.1 _ s).1
      ((isCentredStep_morseChartSub (π := π) h₀ hle j).isPoint_centre
        ((newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
          SSet.{0}).map f z) s))

include hR in
/-- Regular rates pull back. -/
theorem isMorseRate_map (f : m ⟶ m') (s : ExtSimplex m'.unop.len) :
    IsMorseRate h₀ hle j ((newPart (isCentredStep_morseChartSub (π := π) h₀
      hle j).mem_of_simplicial J : SSet.{0}).map f z) (R.comp f.unop.toOrderHom) s := by
  unfold IsMorseRate
  rw [morseCentre_map]
  exact (isSqueezeRate_spatial_iff (d := k + n) (σ := (morseStepFamily h₀ hle j z).toPBordSimplex)
    f.unop.toOrderHom R s).2 (hR _)

/-- Squeezes of equal new families at equal rates are equal. -/
theorem squeezedMorse_congr
    {z' : (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
      SSet.{0}).obj m} {R' : SqueezeRates m.unop.len} {hR' : ∀ s, IsMorseRate h₀ hle j z' R' s}
    (e₁ : z = z') (e₂ : R = R') :
    squeezedMorse h₀ hle j hj z R hR = squeezedMorse h₀ hle j hj z' R' hR' := by
  subst e₁ e₂
  rfl

/-- **The squeeze pulls back.** -/
theorem map_squeezedMorse (f : m ⟶ m') :
    (newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J : SSet.{0}).map f
        (squeezedMorse h₀ hle j hj z R hR) =
      squeezedMorse h₀ hle j hj
        ((newPart (isCentredStep_morseChartSub (π := π) h₀ hle j).mem_of_simplicial J :
          SSet.{0}).map f z)
        (R.comp f.unop.toOrderHom) (isMorseRate_map h₀ hle j z R hR f) :=
  Subtype.ext <| (squeezeRows_spatial (morseStepFamily h₀ hle j z)
    (isCentredFamily_morseCentre h₀ hle j z hj) R hR f.unop.toOrderHom).trans
      (squeezeRows_congr _ _ _ _ (h' := isCentredFamily_morseCentre h₀ hle j _ hj)
        (hR' := isMorseRate_map h₀ hle j z R hR f) rfl (morseCentre_map h₀ hle j z f).symm rfl)

/-- **At the rates one half and one nothing changes.** -/
theorem squeezedMorse_one (ht : ∀ s, R.trim s = 1 / 2) (hl : ∀ s, R.last s = 1)
    (hr : ∀ s, R.rows s = 1) : squeezedMorse h₀ hle j hj z R hR = z :=
  Subtype.ext (squeezeRows_one (morseStepFamily h₀ hle j z)
    (isCentredFamily_morseCentre h₀ hle j z hj) R hR ht hl hr)

/-- **The squeezed family lies in an open set** which holds the low points. -/
theorem mem_of_mem_squeezedMorse
    {U : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex m.unop.len)}
    (hU : ∀ s, IsLowInside (d := k + n) (morseStepFamily h₀ hle j z).toPBordSimplex (rowCount n j)
      (kernelSign n j) (morseCentre h₀ hle j z) (trimLower (morseStepFamily h₀ hle j z).I R.trim)
      (trimUpper (morseStepFamily h₀ hle j z).I R.trim) U s (R.rows s) (R.last s))
    {x : Total 0 (k + (n + 1)) m.unop.len}
    (hx : x ∈ (squeezedMorseFamily h₀ hle j hj z R hR).M) : (x.2.1, x.2.2) ∈ U :=
  mem_of_mem_squeezedTimes (d := k + n) (isCentredFamily_morseCentre h₀ hle j z hj) hU hx.1 hx.2

end TangleGeneral.Higher
