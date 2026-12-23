import Canon.Topology.Knot.LinkingNumber
import Canon.Models.UnknotFraming
import Canon.Models.SlabUnknot
import Canon.Models.LinkingNumber.MeridianCurves
import Canon.Models.LinkingNumber.BandLevels
import Canon.Models.LinkingNumber.Comm
import Canon.Knot.PairLinkingNumber.Sanity

/-!
# Tests for knotted bands

* The core of a band is its middle level and the pushoff its level `1`; the two are disjoint
  knots, and a band is never collapsed onto a curve.
* The flat band `(z, u) ↦ e^{u/2} (re z, im z, 0)` around the unit circle of the plane: its core
  is the circle of radius `e^{1/4}`, its pushoff the circle of radius `e^{1/2}`, and its
  self-linking number is `0`.
* A band whose self-linking number is `1`.
* The self-linking number: a band has at most one, and it depends only on the band over
  `S¹ × [0, 1]`. The flat band has the self-linking number `0` and no other; the band
  `(z, u) ↦ ((1 + c re z) re z, (1 + c re z) im z, 1 / 2 - c im z)`, `c = (2 u - 1) / 16`, whose
  pushoff winds once around its core, has the self-linking number `1` and no other.
* Spanning disks and linking numbers: the flat unit disk spans the unit circle, and a disk
  pinched at its centre spans no knot. Two knots have at most one linking number and a knot has
  none with itself. Two concentric circles of the plane have the linking number `0`. The unit
  circle and the curve `z ↦ (e^{2 re z}, 0, s im z)` form a Hopf link, with linking number `1`
  for `s = -2` and `-1` for `s = 2`.
* Symmetry: `lk(A, B) = lk(B, A)`. On a Hopf link the number agrees with the linking number
  `Knot.lk` of closed curves given by the integral of Gauss.
* An immersed disk need not be embedded: a disk that passes through itself spans a knot whose
  linking number with a curve crossing the disk once is `1`.
* Neither choice of level matters: the core is isotopic to every level and unchanged when the
  band is turned over, and both edges have the same linking number with it.
* Isotopy invariance: the components of isotopic two-component links have the same linking
  number, and two bands whose links of core and pushoff are isotopic have the same self-linking
  number.
-/

namespace KnottedBand

open Set Function

/-! ### Core and pushoff -/

section

variable (b : KnottedBand)

/-- The core of a band is its level `1 / 2` and the pushoff its level `1`. -/
theorem core_apply_and_pushoff_apply (z : Circle) :
    KnottedBand.core b z = b.toFun (z, 1 / 2) ∧ KnottedBand.pushoff b z = b.toFun (z, 1) :=
  ⟨rfl, rfl⟩

/-- The core and the pushoff of a band do not meet. -/
theorem disjoint_range_core_range_pushoff :
    Disjoint (range (KnottedBand.core b)) (range (KnottedBand.pushoff b)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h := b.injOn' (x₁ := (w, 1)) (x₂ := (z, 1 / 2)) ⟨mem_univ _, zero_le_one, le_rfl⟩
    ⟨mem_univ _, by norm_num, by norm_num⟩ hw
  have h2 : (1 : ℝ) = 1 / 2 := congrArg Prod.snd h
  norm_num at h2

/-- A band is not collapsed onto a curve: its map depends on the second variable. -/
theorem not_forall_toFun_eq : ¬ ∀ (z : Circle) (u : ℝ), b.toFun (z, u) = b.toFun (z, 0) := by
  intro h
  have hd : deriv (fun u => b.toFun (Circle.exp 0, u)) 0 = 0 := by
    have e : (fun u => b.toFun (Circle.exp 0, u)) = fun _ => b.toFun (Circle.exp 0, 0) :=
      funext fun u => h _ u
    rw [e]
    exact deriv_const _ _
  exact (b.linearIndependent' 0 0 ⟨le_rfl, zero_le_one⟩).ne_zero 1 hd

end

/-! ### Examples -/

/-- The flat band `(z, u) ↦ e^{u/2} (re z, im z, 0)` around the unit circle of the plane is a
knotted band; its core is the circle of radius `e^{1/4}` and its pushoff the circle of radius
`e^{1/2}`. -/
theorem exists_flat :
    ∃ b : KnottedBand,
      (∀ (z : Circle) (u : ℝ), b.toFun (z, u) =
        !₂[Real.exp (u / 2) * (z : ℂ).re, Real.exp (u / 2) * (z : ℂ).im, 0]) ∧
      (∀ z : Circle, KnottedBand.core b z =
        !₂[Real.exp (1 / 4) * (z : ℂ).re, Real.exp (1 / 4) * (z : ℂ).im, 0]) ∧
      ∀ z : Circle, KnottedBand.pushoff b z =
        !₂[Real.exp (1 / 2) * (z : ℂ).re, Real.exp (1 / 2) * (z : ℂ).im, 0] := by
  have key : ∀ (r : ℝ) (w : ℂ), r • UnknotFramingModel.planeMap w =
      (!₂[r * w.re, r * w.im, 0] : EuclideanSpace ℝ (Fin 3)) := fun r w => by
    rw [UnknotFramingModel.planeMap_apply]
    ext i
    fin_cases i <;> simp
  refine ⟨UnknotFramingModel.unknotBand, fun z u => ?_, fun z => ?_, fun z => ?_⟩
  · exact key _ _
  · rw [UnknotFramingModel.unknotBand_core, key]
  · rw [UnknotFramingModel.unknotBand_pushoff, key]

/-- The flat band has self-linking number `0`. -/
theorem exists_isSelfLinkingNumber_zero :
    ∃ b : KnottedBand,
      (∀ (z : Circle) (u : ℝ), b.toFun (z, u) =
        !₂[Real.exp (u / 2) * (z : ℂ).re, Real.exp (u / 2) * (z : ℂ).im, 0]) ∧
      KnottedBand.IsSelfLinkingNumber b 0 := by
  refine ⟨UnknotFramingModel.unknotBand, fun z u => ?_,
    UnknotFramingModel.isSelfLinkingNumber_unknotBand⟩
  show Real.exp (u / 2) • UnknotFramingModel.planeMap z = _
  rw [UnknotFramingModel.planeMap_apply]
  ext i
  fin_cases i <;> simp

/-- There is a knotted band whose self-linking number is `1`. -/
theorem exists_isSelfLinkingNumber_one :
    ∃ b : KnottedBand, KnottedBand.IsSelfLinkingNumber b 1 :=
  ⟨SlabUnknotModel.slabBand, SlabUnknotModel.isSelfLinkingNumber_slabBand⟩

/-! ### The self-linking number -/

/-- A band has at most one self-linking number: the number of times the pushoff passes through
a disk spanning the core, counted with signs, does not depend on the disk. -/
theorem isSelfLinkingNumber_unique (b : KnottedBand) {n m : ℤ}
    (hn : KnottedBand.IsSelfLinkingNumber b n) (hm : KnottedBand.IsSelfLinkingNumber b m) :
    n = m :=
  MeridianCurves.isLinkingNumber_unique _ _ n m hn hm

/-- The self-linking number of a band depends only on the band itself, the image of
`S¹ × [0, 1]`: two bands that agree there have the same core, the same pushoff and the same
self-linking numbers, whatever their maps are outside. -/
theorem isSelfLinkingNumber_congr (b b' : KnottedBand)
    (h : ∀ (z : Circle), ∀ u ∈ Icc (0 : ℝ) 1, b.toFun (z, u) = b'.toFun (z, u)) :
    KnottedBand.core b = KnottedBand.core b' ∧ KnottedBand.pushoff b = KnottedBand.pushoff b' ∧
      ∀ n : ℤ, KnottedBand.IsSelfLinkingNumber b n ↔ KnottedBand.IsSelfLinkingNumber b' n := by
  have hc : KnottedBand.core b = KnottedBand.core b' :=
    DFunLike.ext _ _ fun z => h z (1 / 2) ⟨by norm_num, by norm_num⟩
  have hp : KnottedBand.pushoff b = KnottedBand.pushoff b' :=
    DFunLike.ext _ _ fun z => h z 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hc, hp, fun n => ?_⟩
  unfold KnottedBand.IsSelfLinkingNumber
  rw [hc, hp]

/-- The flat band `(z, u) ↦ e^{u/2} (re z, im z, 0)` has the self-linking number `0` and no
other: `1`, for one, is not a self-linking number of it. -/
theorem exists_flat_isSelfLinkingNumber_iff :
    ∃ b : KnottedBand,
      (∀ (z : Circle) (u : ℝ), b.toFun (z, u) =
        !₂[Real.exp (u / 2) * (z : ℂ).re, Real.exp (u / 2) * (z : ℂ).im, 0]) ∧
      (∀ n : ℤ, KnottedBand.IsSelfLinkingNumber b n ↔ n = 0) ∧
      ¬ KnottedBand.IsSelfLinkingNumber b 1 := by
  obtain ⟨b, hb, h0⟩ := exists_isSelfLinkingNumber_zero
  have key : ∀ n : ℤ, KnottedBand.IsSelfLinkingNumber b n ↔ n = 0 := fun n =>
    ⟨fun hn => isSelfLinkingNumber_unique b hn h0, fun hn => hn ▸ h0⟩
  exact ⟨b, hb, key, fun h1 => one_ne_zero ((key 1).1 h1)⟩

/-- A band with a full twist. The band
`(z, u) ↦ ((1 + c re z) re z, (1 + c re z) im z, 1 / 2 - c im z)`, where `c = (2 u - 1) / 16`,
has the unit circle at the height `1 / 2` as its core, and its pushoff winds once around the
core. It has the self-linking number `1` and no other: `0` and `-1` are not self-linking
numbers of it. -/
theorem exists_twisted_isSelfLinkingNumber_iff :
    ∃ b : KnottedBand,
      (∀ (z : Circle) (u : ℝ), b.toFun (z, u) =
        !₂[(1 + (2 * u - 1) / 16 * (z : ℂ).re) * (z : ℂ).re,
          (1 + (2 * u - 1) / 16 * (z : ℂ).re) * (z : ℂ).im,
          1 / 2 - (z : ℂ).im * ((2 * u - 1) / 16)]) ∧
      (∀ z : Circle, KnottedBand.core b z = !₂[(z : ℂ).re, (z : ℂ).im, 1 / 2]) ∧
      (∀ n : ℤ, KnottedBand.IsSelfLinkingNumber b n ↔ n = 1) ∧
      ¬ KnottedBand.IsSelfLinkingNumber b 0 ∧ ¬ KnottedBand.IsSelfLinkingNumber b (-1) := by
  have h1 := SlabUnknotModel.isSelfLinkingNumber_slabBand
  have key : ∀ n : ℤ, KnottedBand.IsSelfLinkingNumber SlabUnknotModel.slabBand n ↔ n = 1 :=
    fun n => ⟨fun hn => isSelfLinkingNumber_unique _ hn h1, fun hn => hn ▸ h1⟩
  refine ⟨SlabUnknotModel.slabBand, fun z u => ?_, fun z => ?_, key,
    fun h => zero_ne_one ((key 0).1 h), fun h => by simpa using (key (-1)).1 h⟩
  · show SlabUnknotModel.bandMap (z, u) = _
    ext i
    fin_cases i <;> simp [SlabUnknotModel.bandMap, SlabUnknotModel.offset]
  · show SlabUnknotModel.bandMap (z, 1 / 2) = _
    ext i
    fin_cases i <;> simp [SlabUnknotModel.bandMap, SlabUnknotModel.offset]

end KnottedBand

namespace ParametrizedKnot

open Set Function Metric

/-! ### Spanning disks and linking numbers -/

/-- The flat unit disk `w ↦ (re w, im w, 0)` spans the unit circle of the plane. -/
theorem exists_spanningDisk_flat :
    ∃ (A : ParametrizedKnot) (D : ParametrizedKnot.SpanningDisk A),
      (∀ z : Circle, A z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) ∧
      ∀ w : ℂ, D.toFun w = !₂[w.re, w.im, 0] := by
  refine ⟨MeridianCurves.unitCircle, MeridianCurves.flatDisk, fun z => ?_, fun w => ?_⟩
  · rw [MeridianCurves.unitCircle_apply]
    ext i
    fin_cases i <;> simp
  · show MeridianCurves.planeMap w = _
    rw [MeridianCurves.planeMap_apply]
    ext i
    fin_cases i <;> simp

/-- A spanning disk is an immersed disk: it has no critical point in the closed unit disk. The
pinched disk `w ↦ |w|² (re w, im w, 0)`, which agrees with the flat disk on the unit circle and
is critical at the centre, spans no knot. -/
theorem not_exists_spanningDisk_pinched :
    ¬ ∃ (A : ParametrizedKnot) (D : ParametrizedKnot.SpanningDisk A), ∀ w : ℂ,
      D.toFun w = !₂[(w.re ^ 2 + w.im ^ 2) * w.re, (w.re ^ 2 + w.im ^ 2) * w.im, 0] := by
  rintro ⟨A, D, hD⟩
  have e : D.toFun = fun w : ℂ => (w.re ^ 2 + w.im ^ 2) • MeridianCurves.planeMap w := by
    funext w
    rw [hD w, MeridianCurves.planeMap_apply]
    ext i
    fin_cases i <;> simp
  have h1 : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
    have a : HasFDerivAt (fun w : ℂ => w.re ^ 2) _ (0 : ℂ) :=
      (Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).pow 2
    have b : HasFDerivAt (fun w : ℂ => w.im ^ 2) _ (0 : ℂ) :=
      (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).pow 2
    exact (a.add b).congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun w : ℂ => (w.re ^ 2 + w.im ^ 2) • MeridianCurves.planeMap w) _
      (0 : ℂ) := h1.smul (MeridianCurves.planeMap.hasFDerivAt (x := (0 : ℂ)))
  have h3 : fderiv ℝ D.toFun 0 = 0 := by
    rw [e, h2.fderiv]
    ext v
    simp
  have hinj := D.injective_fderiv' 0 (mem_closedBall_self zero_le_one)
  rw [h3] at hinj
  exact one_ne_zero (hinj (a₁ := (1 : ℂ)) (a₂ := 0) rfl)

/-- Two knots have at most one linking number: the number of times the second knot passes
through a disk spanning the first, counted with signs, does not depend on the disk. -/
theorem isLinkingNumber_unique (A B : ParametrizedKnot) {n m : ℤ}
    (hn : ParametrizedKnot.IsLinkingNumber A B n) (hm : ParametrizedKnot.IsLinkingNumber A B m) :
    n = m :=
  MeridianCurves.isLinkingNumber_unique A B n m hn hm

/-- A linking number is defined for disjoint knots only: a knot has no linking number with
itself. -/
theorem not_isLinkingNumber_self (A : ParametrizedKnot) (n : ℤ) :
    ¬ ParametrizedKnot.IsLinkingNumber A A n := fun h =>
  Set.disjoint_left.1 h.1 (mem_range_self (1 : Circle)) (mem_range_self 1)

/-- Two unlinked circles. The concentric circles of the radii `e^{1/4}` and `e^{1/2}` in the
plane have the linking number `0`, and no other integer is a linking number of them: the flat
disk spanned by the smaller circle does not meet the larger one. -/
theorem exists_unlinked :
    ∃ A B : ParametrizedKnot,
      (∀ z : Circle, A z = !₂[Real.exp (1 / 4) * (z : ℂ).re, Real.exp (1 / 4) * (z : ℂ).im, 0]) ∧
      (∀ z : Circle, B z = !₂[Real.exp (1 / 2) * (z : ℂ).re, Real.exp (1 / 2) * (z : ℂ).im, 0]) ∧
      ∀ n : ℤ, ParametrizedKnot.IsLinkingNumber A B n ↔ n = 0 := by
  have key : ∀ (r : ℝ) (w : ℂ), r • UnknotFramingModel.planeMap w =
      (!₂[r * w.re, r * w.im, 0] : EuclideanSpace ℝ (Fin 3)) := fun r w => by
    rw [UnknotFramingModel.planeMap_apply]
    ext i
    fin_cases i <;> simp
  have h0 : ParametrizedKnot.IsLinkingNumber UnknotFramingModel.unknotBand.core
      UnknotFramingModel.unknotBand.pushoff 0 :=
    UnknotFramingModel.isSelfLinkingNumber_unknotBand
  refine ⟨UnknotFramingModel.unknotBand.core, UnknotFramingModel.unknotBand.pushoff,
    fun z => ?_, fun z => ?_,
    fun n => ⟨fun hn => isLinkingNumber_unique _ _ hn h0, fun hn => hn ▸ h0⟩⟩
  · rw [UnknotFramingModel.unknotBand_core, key]
  · rw [UnknotFramingModel.unknotBand_pushoff, key]

/-- A Hopf link with linking number `1`. The closed curve `z ↦ (e^{2 re z}, 0, -2 im z)` of a
vertical plane passes once through the flat disk spanned by the unit circle of the horizontal
plane, upwards at the point `(e^{-2}, 0, 0)`. The linking number of the unit circle with this
curve is `1`, and no other integer is. -/
theorem exists_hopf_pos :
    ∃ A B : ParametrizedKnot,
      (∀ z : Circle, A z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) ∧
      (∀ z : Circle, B z = !₂[Real.exp (2 * (z : ℂ).re), 0, -2 * (z : ℂ).im]) ∧
      ∀ n : ℤ, ParametrizedKnot.IsLinkingNumber A B n ↔ n = 1 := by
  have hs : (-2 : ℝ) ≠ 0 := by norm_num
  have h1 := MeridianCurves.isLinkingNumber_merid_of_neg (-2) hs (by norm_num)
  refine ⟨MeridianCurves.unitCircle, MeridianCurves.meridianKnot (-2) hs, fun z => ?_, fun z => ?_,
    fun n => ⟨fun hn => isLinkingNumber_unique _ _ hn h1, fun hn => hn ▸ h1⟩⟩
  · rw [MeridianCurves.unitCircle_apply]
    ext i
    fin_cases i <;> simp
  · rw [MeridianCurves.meridianKnot_apply]
    ext i
    fin_cases i <;> simp

/-- The mirror image, a Hopf link with linking number `-1`. The closed curve
`z ↦ (e^{2 re z}, 0, 2 im z)` passes through the flat disk spanned by the unit circle
downwards. The linking number of the unit circle with this curve is `-1`, and no other integer
is. -/
theorem exists_hopf_neg :
    ∃ A B : ParametrizedKnot,
      (∀ z : Circle, A z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) ∧
      (∀ z : Circle, B z = !₂[Real.exp (2 * (z : ℂ).re), 0, 2 * (z : ℂ).im]) ∧
      ∀ n : ℤ, ParametrizedKnot.IsLinkingNumber A B n ↔ n = -1 := by
  have hs : (2 : ℝ) ≠ 0 := by norm_num
  have h1 := MeridianCurves.isLinkingNumber_merid_of_pos 2 hs (by norm_num)
  refine ⟨MeridianCurves.unitCircle, MeridianCurves.meridianKnot 2 hs, fun z => ?_, fun z => ?_,
    fun n => ⟨fun hn => isLinkingNumber_unique _ _ hn h1, fun hn => hn ▸ h1⟩⟩
  · rw [MeridianCurves.unitCircle_apply]
    ext i
    fin_cases i <;> simp
  · rw [MeridianCurves.meridianKnot_apply]
    ext i
    fin_cases i <;> simp

/-- The linking number is an isotopy invariant of two-component links: if the knots `A`, `B`
are the components of a link and the knots `A'`, `B'` the components of an isotopic link, then
a linking number of `A` with `B` is equal to a linking number of `A'` with `B'`. -/
theorem isLinkingNumber_eq_of_isotopic {L L' : ParametrizedLink 2} (h : L.Isotopic L')
    {A B A' B' : ParametrizedKnot} (hA : ∀ z, A z = L.toFun (0, z))
    (hB : ∀ z, B z = L.toFun (1, z)) (hA' : ∀ z, A' z = L'.toFun (0, z))
    (hB' : ∀ z, B' z = L'.toFun (1, z)) {n m : ℤ}
    (hn : ParametrizedKnot.IsLinkingNumber A B n)
    (hm : ParametrizedKnot.IsLinkingNumber A' B' m) : n = m := by
  obtain ⟨hAB, D, hT, rfl⟩ := hn
  obtain ⟨hAB', D', hT', rfl⟩ := hm
  have e1 := Linking.Disk.lkCount_eq_sum A B hAB D.toFun D.contDiff' D.boundary' hT
  have e2 := Linking.Disk.lkCount_eq_sum A' B' hAB' D'.toFun D'.contDiff' D'.boundary' hT'
  have e3 : A.lkCount B = L.lk 0 1 := by
    unfold ParametrizedKnot.lkCount ParametrizedLink.lk
    congr 1 <;> ext u : 1 <;> simp [ParametrizedKnot.loop, ParametrizedLink.loop, hA, hB]
  have e4 : A'.lkCount B' = L'.lk 0 1 := by
    unfold ParametrizedKnot.lkCount ParametrizedLink.lk
    congr 1 <;> ext u : 1 <;> simp [ParametrizedKnot.loop, ParametrizedLink.loop, hA', hB']
  have e5 : L.lk 0 1 = L'.lk 0 1 := ParametrizedLink.lk_eq_of_isotopic h (by decide)
  exact e1.symm.trans (e3.trans (e5.trans (e4.symm.trans e2)))

end ParametrizedKnot

namespace KnottedBand

/-- The self-linking number is an isotopy invariant: if the link formed by the core and the
pushoff of a band is isotopic to the link formed by the core and the pushoff of another band,
then a self-linking number of the first band is equal to a self-linking number of the
second. -/
theorem isSelfLinkingNumber_eq_of_isotopic (b b' : KnottedBand) {L L' : ParametrizedLink 2}
    (h : L.Isotopic L')
    (hL : ∀ z, L.toFun (0, z) = KnottedBand.core b z ∧ L.toFun (1, z) = KnottedBand.pushoff b z)
    (hL' : ∀ z, L'.toFun (0, z) = KnottedBand.core b' z ∧
      L'.toFun (1, z) = KnottedBand.pushoff b' z) {n m : ℤ}
    (hn : KnottedBand.IsSelfLinkingNumber b n) (hm : KnottedBand.IsSelfLinkingNumber b' m) :
    n = m :=
  ParametrizedKnot.isLinkingNumber_eq_of_isotopic h (fun z => (hL z).1.symm)
    (fun z => (hL z).2.symm) (fun z => (hL' z).1.symm) (fun z => (hL' z).2.symm) hn hm

end KnottedBand

namespace KnottedBand

open Set Function
open scoped ContDiff

/-! ### Both partial derivatives are needed -/

/-- The derivative across a band must not vanish either: the map
`(z, u) ↦ e^{(u - 1/2)³} (re z, im z, 0)` is smooth and injective and its derivative along the
circle vanishes nowhere, but its derivative across the band vanishes at the level `1 / 2`; no
knotted band has this map. -/
theorem not_exists_stalled (f : Circle × ℝ → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ (z : Circle) (u : ℝ), f (z, u) =
      !₂[Real.exp ((u - 1 / 2) ^ 3) * (z : ℂ).re, Real.exp ((u - 1 / 2) ^ 3) * (z : ℂ).im, 0]) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (Circle.exp p.1, p.2)) ∧ InjOn f (univ ×ˢ Icc 0 1) ∧
      (∀ t u : ℝ, deriv (fun t => f (Circle.exp t, u)) t ≠ 0) ∧
      ¬ ∃ b : KnottedBand, b.toFun = f := by
  have hf' : ∀ (z : Circle) (u : ℝ),
      f (z, u) = Real.exp ((u - 1 / 2) ^ 3) • UnknotFramingModel.planeMap z := fun z u => by
    rw [hf, UnknotFramingModel.planeMap_apply]
    ext i
    fin_cases i <;> simp
  have hexp : ∀ t u : ℝ, f (Circle.exp t, u) = Real.exp ((u - 1 / 2) ^ 3) •
      (Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) := fun t u => by
    rw [hf', UnknotFramingModel.planeMap_exp]
  refine ⟨?_, ?_, fun t u h => ?_, ?_⟩
  · simp only [hexp]
    exact (Real.contDiff_exp.comp ((contDiff_snd.sub contDiff_const).pow 3)).smul
      (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const))
  · rintro ⟨z, u⟩ - ⟨z', u'⟩ - h
    rw [hf', hf'] at h
    have hsq := UnknotFramingModel.planeMap_sq h
    rw [UnknotFramingModel.circle_sq, UnknotFramingModel.circle_sq, mul_one, mul_one] at hsq
    have huu : Real.exp ((u - 1 / 2) ^ 3) = Real.exp ((u' - 1 / 2) ^ 3) :=
      (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 hsq
    rw [huu] at h
    have hz := smul_right_injective _ (Real.exp_pos ((u' - 1 / 2) ^ 3)).ne' h
    have h0 := congrArg (· 0) hz; have h1 := congrArg (· 1) hz
    simp [UnknotFramingModel.planeMap_apply] at h0 h1
    have hu : u = u' := by
      have h3 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective
        (Real.exp_injective huu)
      linarith
    exact Prod.ext (Circle.ext (Complex.ext h0 h1)) hu
  · have hd : deriv (fun t => f (Circle.exp t, u)) t = Real.exp ((u - 1 / 2) ^ 3) •
        (-Real.sin t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          Real.cos t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
      simp only [hexp]
      exact ((UnknotFramingModel.hasDerivAt_circ _ _ t).const_smul
        (Real.exp ((u - 1 / 2) ^ 3))).deriv
    rw [hd] at h
    have E0 := congrArg (· 0) h; have E1 := congrArg (· 1) h
    simp at E0 E1
    have hE := (Real.exp_pos ((u - 1 / 2) ^ 3)).ne'
    have hs : Real.sin t = 0 := by simpa [hE] using E0
    have hc : Real.cos t = 0 := by simpa [hE] using E1
    have := Real.sin_sq_add_cos_sq t
    rw [hs, hc] at this
    norm_num at this
  · rintro ⟨b, rfl⟩
    refine (b.linearIndependent' 0 (1 / 2) ⟨by norm_num, by norm_num⟩).ne_zero 1 ?_
    show deriv (fun u => b.toFun (Circle.exp 0, u)) (1 / 2) = 0
    simp only [hf']
    have hg : HasDerivAt (fun u : ℝ => Real.exp ((u - 1 / 2) ^ 3))
        (Real.exp (((1 / 2 : ℝ) - 1 / 2) ^ 3) * (3 * ((1 / 2 : ℝ) - 1 / 2) ^ 2 * 1)) (1 / 2) :=
      (Real.hasDerivAt_exp _).comp (1 / 2 : ℝ)
        (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3)
    rw [(hg.smul_const (UnknotFramingModel.planeMap (Circle.exp 0))).deriv]
    norm_num

end KnottedBand

namespace KnottedBand

open Set Function
open scoped ContDiff

/-! ### The choice of the levels -/

/-- The core is isotopic to every level of the band, so any level would represent the same
knot type. -/
theorem core_isotopic_level (b : KnottedBand) :
    ∀ u ∈ Icc (0 : ℝ) 1, ∃ K : ParametrizedKnot,
      (∀ z, K z = b.toFun (z, u)) ∧ (KnottedBand.core b).Isotopic K :=
  fun u hu => ⟨KnottedBand.level b u hu, fun _ => rfl, isotopic_core_level b u hu⟩

/-- A band can be turned over, `u ↦ 1 - u`; this keeps the core and exchanges the edges. -/
theorem exists_turnedOver (b : KnottedBand) :
    ∃ b' : KnottedBand, (∀ z u, b'.toFun (z, u) = b.toFun (z, 1 - u)) ∧
      KnottedBand.core b' = KnottedBand.core b ∧
      ∀ z, KnottedBand.pushoff b' z = b.toFun (z, 0) := by
  refine ⟨{ toFun := fun p => b.toFun (p.1, 1 - p.2), contDiff' := ?_, injOn' := ?_,
            linearIndependent' := ?_ }, fun _ _ => rfl, ?_, fun z => ?_⟩
  · exact b.contDiff'.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  · rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨w, v⟩ ⟨-, hv⟩ h
    have e := b.injOn' (x₁ := (z, 1 - u)) (x₂ := (w, 1 - v))
      ⟨mem_univ _, by constructor <;> linarith [hu.1, hu.2]⟩
      ⟨mem_univ _, by constructor <;> linarith [hv.1, hv.2]⟩ h
    simp only [Prod.mk.injEq, sub_right_inj] at e
    exact Prod.ext e.1 e.2
  · intro t u hu
    have h := b.linearIndependent' t (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    dsimp only
    rw [deriv_comp_const_sub (fun v => b.toFun (Circle.exp t, v)) 1 u]
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    have h' := h x (-y) (by simpa using hxy)
    exact ⟨h'.1, neg_eq_zero.1 h'.2⟩
  · refine DFunLike.ext _ _ fun z => ?_
    show b.toFun (z, 1 - 1 / 2) = b.toFun (z, 1 / 2)
    norm_num
  · show b.toFun (z, 1 - 1) = _
    norm_num

/-- Turning the flat band over leaves its core where it was; of all levels only the middle
one has this property. -/
theorem exists_flat_turnedOver :
    ∃ b b' : KnottedBand,
      (∀ (z : Circle) (u : ℝ), b.toFun (z, u) =
        !₂[Real.exp (u / 2) * (z : ℂ).re, Real.exp (u / 2) * (z : ℂ).im, 0]) ∧
      (∀ z u, b'.toFun (z, u) = b.toFun (z, 1 - u)) ∧
      KnottedBand.core b' = KnottedBand.core b := by
  obtain ⟨b, hb, -⟩ := exists_flat
  obtain ⟨b', h, hc, -⟩ := exists_turnedOver b
  exact ⟨b, b', hb, h, hc⟩

/-- Either edge serves as the pushoff: the linking number of the core with the edge `u = 0` is
equal to the self-linking number. -/
theorem isSelfLinkingNumber_eq_of_other_edge (b : KnottedBand) (K : ParametrizedKnot)
    (hK : ∀ z, K z = b.toFun (z, 0)) {n m : ℤ} (hn : KnottedBand.IsSelfLinkingNumber b n)
    (hm : ParametrizedKnot.IsLinkingNumber (KnottedBand.core b) K m) : n = m := by
  have e : K = KnottedBand.level b 0 ⟨le_rfl, zero_le_one⟩ := DFunLike.ext _ _ hK
  subst e
  obtain ⟨h1, D, hT, rfl⟩ := hn
  obtain ⟨h2, D', hT', rfl⟩ := hm
  have e1 := Linking.Disk.lkCount_eq_sum _ _ h1 D.toFun D.contDiff' D.boundary' hT
  have e2 := Linking.Disk.lkCount_eq_sum _ _ h2 D'.toFun D'.contDiff' D'.boundary' hT'
  exact e1.symm.trans ((lkCount_core_level_zero b).symm.trans e2)

end KnottedBand

namespace ParametrizedKnot

open Set Function Real

/-- **Symmetry**, `lk(A, B) = lk(B, A)`: counting the passages of `B` through a disk spanned by
`A` gives what the passages of `A` through a disk spanned by `B` give. -/
theorem isLinkingNumber_symm (A B : ParametrizedKnot) {n m : ℤ}
    (hn : ParametrizedKnot.IsLinkingNumber A B n) (hm : ParametrizedKnot.IsLinkingNumber B A m) :
    n = m := by
  obtain ⟨hAB, D, hT, rfl⟩ := hn
  obtain ⟨hBA, D', hT', rfl⟩ := hm
  have e1 := Linking.Disk.lkCount_eq_sum A B hAB D.toFun D.contDiff' D.boundary' hT
  have e2 := Linking.Disk.lkCount_eq_sum B A hBA D'.toFun D'.contDiff' D'.boundary' hT'
  have e3 : B.lkCount A = A.lkCount B :=
    Linking.lk_comm A.loop B.loop (Linking.Disk.loop_closed A) (Linking.Disk.loop_closed B)
      fun u v h => Set.disjoint_left.1 hAB (mem_range_self (Circle.exp (2 * π * (u : ℝ))))
        ⟨Circle.exp (2 * π * (v : ℝ)), (Linking.coords_injective h).symm⟩
  exact e1.symm.trans (e3.symm.trans e2)

/-- The linking number of knots and the linking number `Knot.lk` of closed curves agree on the
Hopf link formed by the unit circle and the curve `z ↦ (e^{2 re z}, 0, -2 im z)`: both are `1`. -/
theorem exists_hopf_eq_lk :
    ∃ A B : ParametrizedKnot, ParametrizedKnot.IsLinkingNumber A B 1 ∧
      Knot.lk (fun t => A (Circle.exp t)) (fun t => B (Circle.exp t)) = 1 := by
  have hs : (-2 : ℝ) ≠ 0 := by norm_num
  refine ⟨MeridianCurves.unitCircle, MeridianCurves.meridianKnot (-2) hs,
    MeridianCurves.isLinkingNumber_merid_of_neg (-2) hs (by norm_num), ?_⟩
  set r₀ : ℝ := Real.exp (-2) with hr₀
  have hr : 0 < r₀ ∧ r₀ < 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s =>
    ((r₀ - u) * cos s) • !₂[1, 0, 0] + ((r₀ - u) * sin s) • !₂[0, 1, 0] with hH
  have hB : (fun t => MeridianCurves.meridianKnot (-2) hs (Circle.exp t)) = fun t =>
      (!₂[Real.exp (2 * cos t), 0, -2 * sin t] : EuclideanSpace ℝ (Fin 3)) := by
    funext t
    rw [MeridianCurves.meridianKnot_exp]
    ext i
    fin_cases i <;> simp
  have hper : ∀ t : ℝ, Circle.exp (t + 2 * π) = Circle.exp t := fun t => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hd1 : HasDerivAt (fun v => H v 0) (-(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) 0 := by
    simpa [hH] using ((hasDerivAt_id (0 : ℝ)).const_sub r₀).smul_const
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
  have hd2 : HasDerivAt (H 0) (r₀ • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 0 := by
    simpa [hH, Pi.add_def] using (((hasDerivAt_cos (0 : ℝ)).const_mul r₀).smul_const
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
        (((hasDerivAt_sin (0 : ℝ)).const_mul r₀).smul_const
          (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))
  have hd3 : deriv (fun t => MeridianCurves.meridianKnot (-2) hs (Circle.exp t)) π 2 = 2 := by
    have := MeridianCurves.meridianKnot_velocity (-2) hs π
    simpa [ParametrizedKnot.velocity] using this
  have hdet : Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v 0) 0), ⇑(deriv (H 0) 0),
      ⇑(deriv (fun t => MeridianCurves.meridianKnot (-2) hs (Circle.exp t)) π)]) = 2 * r₀ := by
    rw [hd1.deriv, hd2.deriv]
    simp [Matrix.det_fin_three, hd3]
    ring
  have key := Knot.LkSanity.lk_eq_sum_sign_of_disc
    (A := fun t => MeridianCurves.unitCircle (Circle.exp t))
    (B := fun t => MeridianCurves.meridianKnot (-2) hs (Circle.exp t))
    ((MeridianCurves.meridianKnot (-2) hs).contDiff'.of_le ENat.LEInfty.out)
    (fun t => by simp only [hper]) (H := H) (a := r₀ - 1) (b := r₀) (x₀ := -π) (y₀ := 0)
    (by linarith [hr.2]) hr.1 (by simp only [hH]; fun_prop)
    (fun u s => by simp [hH])
    (funext fun s => by
      simp only [MeridianCurves.unitCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ext i
      fin_cases i <;> simp [hH])
    (fun s => by simp [hH]) {((0 : ℝ), π)}
    (by simp [Real.pi_pos])
    (by
      intro p hp
      rw [Finset.mem_singleton.1 hp]
      show H 0 0 = MeridianCurves.meridianKnot (-2) hs (Circle.exp π)
      rw [congrFun hB π]
      ext i
      fin_cases i <;> simp [hH, hr₀])
    (by
      intro u hu s t h
      rw [congrFun hB t] at h
      have h0 : (r₀ - u) * cos s = Real.exp (2 * cos t) := by simpa [hH] using congrArg (· 0) h
      have h1 : (r₀ - u) * sin s = 0 := by simpa [hH] using congrArg (· 1) h
      have h2 : sin t = 0 := by simpa [hH] using (congrArg (· 2) h).symm
      have hu0 : 0 ≤ r₀ - u ∧ r₀ - u ≤ 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hne : r₀ - u ≠ 0 := fun e => (Real.exp_pos (2 * cos t)).ne (by simpa [e] using h0)
      have hss : sin s = 0 := (mul_eq_zero.1 h1).resolve_left hne
      have hcs : cos s = 1 := by
        rcases (Real.sin_eq_zero_iff_cos_eq.1 hss) with e | e
        · exact e
        · rw [e] at h0
          nlinarith [Real.exp_pos (2 * cos t)]
      rw [hcs, mul_one] at h0
      have hct : cos t = -1 := by
        rcases (Real.sin_eq_zero_iff_cos_eq.1 h2) with e | e
        · have := Real.add_one_le_exp (2 : ℝ)
          rw [e, mul_one] at h0
          linarith [hu0.2]
        · exact e
      rw [hct, mul_neg_one, ← hr₀] at h0
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).1 hcs
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hct
      exact ⟨by linarith, ((0 : ℝ), π), Finset.mem_singleton_self _, ⟨m, by linarith⟩,
        ⟨k, hk.symm⟩⟩)
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      simp only [hdet]
      exact (mul_pos two_pos hr.1).ne')
  rw [Finset.sum_singleton, hdet, Real.sign_of_pos (mul_pos two_pos hr.1)] at key
  exact_mod_cast key

end ParametrizedKnot

namespace ParametrizedKnot

open Set Function Real Metric
open scoped ContDiff

/-- **A disk that passes through itself.** The map
`x + iy ↦ (e^{2π(x+1)} cos 2πy, e^{2π(x+1)} sin 2πy, y (x² + y² - 1/4))` immerses the closed unit
disk, takes the same value at `± i/2`, and is injective on the unit circle. So it spans a knot,
and the linking number of this knot with `z ↦ (e^{2 re z}, 0, 2 im z)`, which crosses the disk
once, is `1`. -/
theorem exists_immersed_not_injOn :
    ∃ (A B : ParametrizedKnot) (D : ParametrizedKnot.SpanningDisk A),
      (∀ w : ℂ, D.toFun w = !₂[Real.exp (2 * π * (w.re + 1)) * cos (2 * π * w.im),
        Real.exp (2 * π * (w.re + 1)) * sin (2 * π * w.im),
        w.im * (w.re ^ 2 + w.im ^ 2 - 1 / 4)]) ∧
      ¬ InjOn D.toFun (closedBall (0 : ℂ) 1) ∧
      (∀ z : Circle, B z = !₂[Real.exp (2 * (z : ℂ).re), 0, 2 * (z : ℂ).im]) ∧
      ParametrizedKnot.IsLinkingNumber A B 1 := by
  set E : ℂ → ℂ := fun w => Complex.exp (2 * (π : ℂ) * (w + 1)) with hE
  set h : ℂ → ℝ := fun w => w.im * (w.re ^ 2 + w.im ^ 2 - 1 / 4) with hh
  set D : ℂ → EuclideanSpace ℝ (Fin 3) := fun w =>
    (E w).re • !₂[1, 0, 0] + (E w).im • !₂[0, 1, 0] + h w • !₂[0, 0, 1] with hDdef
  have hD : ∀ w, D w = !₂[Real.exp (2 * π * (w.re + 1)) * cos (2 * π * w.im),
      Real.exp (2 * π * (w.re + 1)) * sin (2 * π * w.im), h w] := fun w => by
    ext i
    fin_cases i <;> simp [hDdef, hE, Complex.exp_re, Complex.exp_im]
  have hre : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hEs : ContDiff ℝ ∞ E :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp ((contDiff_const (c := (2 * π : ℂ))).mul
      (contDiff_id.add (contDiff_const (c := (1 : ℂ)))))
  have hhs : ContDiff ℝ ∞ h :=
    him.mul (((hre.pow 2).add (him.pow 2)).sub contDiff_const)
  have hDs : ContDiff ℝ ∞ D :=
    (((hre.comp hEs).smul contDiff_const).add ((him.comp hEs).smul contDiff_const)).add
      (hhs.smul contDiff_const)
  -- The first two coordinates of the derivative are those of a complex multiplication.
  have hcoord : ∀ w v : ℂ, fderiv ℝ D w v 0 = (2 * (π : ℂ) * E w * v).re ∧
      fderiv ℝ D w v 1 = (2 * (π : ℂ) * E w * v).im := by
    intro w v
    have hd : HasDerivAt E (E w * (2 * (π : ℂ) * 1)) w :=
      (Complex.hasDerivAt_exp _).comp w (((hasDerivAt_id w).add_const 1).const_mul (2 * (π : ℂ)))
    have hE' := hd.hasFDerivAt.restrictScalars ℝ
    have hd' := (((Complex.reCLM.hasFDerivAt.comp w hE').smul_const
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
        ((Complex.imCLM.hasFDerivAt.comp w hE').smul_const
          (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))).add
      (((hhs.differentiable (by simp)).differentiableAt (x := w)).hasFDerivAt.smul_const
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
    have hd'' : fderiv ℝ D w = _ := hd'.fderiv
    rw [hd'']
    constructor <;> simp <;> ring
  have hinj : ∀ w, Injective (fderiv ℝ D w) := fun w => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : 2 * (π : ℂ) * E w * v = 0 :=
      Complex.ext (by rw [← (hcoord w v).1, hv]; simp) (by rw [← (hcoord w v).2, hv]; simp)
    simpa [hE, Real.pi_ne_zero, Complex.exp_ne_zero] using h0
  -- A point of the disk over the half plane `y = 0`, `0 < x`.
  have hplane : ∀ w : ℂ, ∀ a : ℝ, 0 < a → D w 0 = a → D w 1 = 0 →
      ∃ k : ℤ, (k : ℝ) = w.im ∧ Real.exp (2 * π * (w.re + 1)) = a := by
    intro w a ha h0 h1
    rw [hD] at h0 h1
    simp at h0 h1
    have hc : cos (2 * π * w.im) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with e | e
      · exact e
      · rw [e] at h0; linarith [Real.exp_pos (2 * π * (w.re + 1))]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    refine ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith), ?_⟩
    rwa [hc, mul_one] at h0
  have hbd : Injective fun z : Circle => D z := by
    intro z w e
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := MeridianCurves.circle_sq z
    have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := MeridianCurves.circle_sq w
    simp only [hD] at e
    have e0 := congrArg (· 0) e; have e1 := congrArg (· 1) e; have e2 := congrArg (· 2) e
    simp [hh, hz, hw] at e0 e1 e2
    have him' : (z : ℂ).im = (w : ℂ).im := e2.resolve_right (by norm_num)
    rw [him'] at e0 e1
    refine Circle.ext (Complex.ext ?_ him')
    have hx : Real.exp (2 * π * ((z : ℂ).re + 1)) = Real.exp (2 * π * ((w : ℂ).re + 1)) := by
      have := sin_sq_add_cos_sq (2 * π * (w : ℂ).im)
      linear_combination (cos (2 * π * (w : ℂ).im)) * e0 + (sin (2 * π * (w : ℂ).im)) * e1 -
        (Real.exp (2 * π * ((z : ℂ).re + 1)) - Real.exp (2 * π * ((w : ℂ).re + 1))) * this
    have := mul_left_cancel₀ Real.two_pi_pos.ne' (Real.exp_injective hx)
    linarith
  let A : ParametrizedKnot :=
    { toFun := fun z => D z
      injective' := hbd
      contDiff' := by
        simp only [Circle.coe_exp]
        exact hDs.comp (((Complex.contDiff_exp (𝕜 := ℝ)).comp
          ((Complex.ofRealCLM.contDiff).mul contDiff_const)))
      deriv_ne_zero' := fun t => by
        have hd : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ))
            (Complex.exp (t * Complex.I) * Complex.I) t := by
          simp only [Circle.coe_exp]
          simpa using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.comp_ofReal
        have := ((hDs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hd
        rw [show (fun t : ℝ => D (Circle.exp t : ℂ)) = D ∘ fun t : ℝ => ((Circle.exp t : Circle) : ℂ)
          from rfl, this.deriv]
        exact (map_ne_zero_iff _ (hinj _)).2 (by simp [Complex.exp_ne_zero, Complex.I_ne_zero]) }
  let S : ParametrizedKnot.SpanningDisk A :=
    { toFun := D, contDiff' := hDs, injective_fderiv' := fun w _ => hinj w,
      boundary' := fun _ => rfl }
  have hs : (2 : ℝ) ≠ 0 := two_ne_zero
  set B := MeridianCurves.meridianKnot 2 hs
  have hB : ∀ t : ℝ, B (Circle.exp t) = !₂[Real.exp (2 * cos t), 0, 2 * sin t] := fun t => by
    rw [MeridianCurves.meridianKnot_exp]
    ext i
    fin_cases i <;> simp
  set w₀ : ℂ := ((1 / π - 1 : ℝ) : ℂ) with hw₀
  have hw₀' : w₀.re = 1 / π - 1 ∧ w₀.im = 0 := by simp [hw₀]
  have hπ : 1 / π < 1 := by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hhit₀ : D w₀ = B (Circle.exp 0) := by
    rw [hB, hD]
    ext i
    fin_cases i <;> simp [hh, hw₀'.1, hw₀'.2]
  have hhit : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ t, D w = B (Circle.exp t) →
      w = w₀ ∧ cos t = 1 ∧ sin t = 0 := by
    intro w hw t e
    rw [hB] at e
    obtain ⟨k, hk, hx⟩ := hplane w _ (Real.exp_pos (2 * cos t))
      (by rw [e]; simp) (by rw [e]; simp)
    have hx' : π * (w.re + 1) = cos t := by linarith [Real.exp_injective hx]
    have h2 : h w = 2 * sin t := by simpa [hD] using congrArg (· 2) e
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have h' := Complex.sq_norm w
      rw [Complex.normSq_apply] at h'
      nlinarith [norm_nonneg w]
    have hy : w.im = 0 := by
      by_contra hne
      have hk0 : k ≠ 0 := fun e' => hne (by rw [← hk, e', Int.cast_zero])
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast (Int.add_one_le_iff.2 (sq_pos_iff.2 hk0) : (0 : ℤ) + 1 ≤ k ^ 2)
      rw [hk] at hk1
      have hre0 : w.re = 0 := by nlinarith
      rw [hre0] at hx'
      linarith [cos_le_one t, Real.pi_gt_three]
    have hst : sin t = 0 := by
      simp [hh, hy] at h2
      linarith
    have hge : -1 ≤ w.re := (MeridianCurves.re_le_of_disk (by simpa using hw)).1
    have hct : cos t = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hst with e' | e'
      · exact e'
      · rw [e'] at hx'; nlinarith [Real.pi_pos]
    refine ⟨Complex.ext ?_ (by rw [hy, hw₀'.2]), hct, hst⟩
    rw [hw₀'.1, eq_sub_iff_add_eq, eq_div_iff Real.pi_ne_zero, mul_comm, hx', hct]
  have hmem : w₀ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hw₀, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [one_div_pos.2 Real.pi_pos]
  have hI : S.intersections B = {w₀} := by
    ext w
    constructor
    · rintro ⟨hw, z, hz⟩
      rw [← Circle.exp_arg z] at hz
      exact (hhit w (by simpa using hw) _ hz.symm).1
    · rintro rfl
      exact ⟨hmem, _, hhit₀.symm⟩
  have hdet : ∀ t, D w₀ = B (Circle.exp t) → 0 < S.frameDet B w₀ t := by
    intro t e
    obtain ⟨-, hct, hst⟩ := hhit w₀ (by simpa using hmem) t e
    have hv : B.velocity t = !₂[0, 0, 2] := by
      simp only [ParametrizedKnot.velocity, B, MeridianCurves.meridianKnot_exp]
      rw [(MeridianCurves.hasDerivAt_merid 2 t).deriv]
      ext i
      fin_cases i <;> simp [hct, hst]
    have hE₀ : E w₀ = (Real.exp 2 : ℂ) := by
      rw [hE, Complex.ofReal_exp]
      simp only [hw₀]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
      ring
    show 0 < Matrix.det (Matrix.of
      ![⇑(fderiv ℝ D w₀ 1), ⇑(fderiv ℝ D w₀ Complex.I), ⇑(B.velocity t)])
    obtain ⟨a0, a1⟩ := hcoord w₀ 1
    obtain ⟨b0, b1⟩ := hcoord w₀ Complex.I
    rw [hE₀] at a0 a1 b0 b1
    simp [Matrix.det_fin_three, hv, a0, a1, b0, b1, Complex.exp_re, Complex.exp_im]
  refine ⟨A, B, S, fun w => hD w, ?_, fun z => ?_, ?_, S, ⟨?_, ?_⟩, ?_⟩
  · intro hinjOn
    have hball : ∀ y : ℝ, |y| ≤ 1 → (y : ℂ) * Complex.I ∈ closedBall (0 : ℂ) 1 := fun y hy => by
      simpa [mem_closedBall_zero_iff] using hy
    have he : D (((1 / 2 : ℝ) : ℂ) * Complex.I) = D (((-1 / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hD, hD]
      simp [hh]
      norm_num
      ring_nf
      simp
    have := congrArg Complex.im
      (hinjOn (hball _ (by norm_num)) (hball _ (by norm_num)) he)
    simp at this
    linarith
  · rw [MeridianCurves.meridianKnot_apply]
    ext i
    fin_cases i <;> simp
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨v, hv⟩
    rw [← Circle.exp_arg v] at hv
    have e := (hhit z (Circle.norm_coe z).le _ hv.symm).1
    have := congrArg (‖·‖) e
    rw [Circle.norm_coe, hw₀, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_neg (by linarith)] at this
    linarith [one_div_pos.2 Real.pi_pos]
  · rw [hI]; exact finite_singleton _
  · intro w hw t e
    rw [hI, mem_singleton_iff] at hw
    subst hw
    exact (hdet t e).ne'
  · have hsign : S.localSign B w₀ = 1 :=
      if_pos ⟨0, hhit₀, hdet 0 hhit₀⟩
    rw [SpanningDisk.intersectionNumber, hI, finsum_mem_singleton, hsign]

end ParametrizedKnot
