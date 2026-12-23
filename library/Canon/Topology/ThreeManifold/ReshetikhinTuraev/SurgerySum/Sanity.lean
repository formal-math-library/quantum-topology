import Canon.Topology.ThreeManifold.ReshetikhinTuraev.SurgerySum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

universe w w₁ w₂ w₃

open Set CategoryTheory MonoidalCategory Limits
open scoped unitInterval
open Real

namespace SurgerySumCheck

variable {Lab : Type w}

/-- An annulus in `S` carries its new label.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem label_relabelAnnuli_of_mem (T : RibbonTangle Lab) (S : Finset (Fin T.annuli))
    (l : S → Lab) (j : Fin T.annuli) (h : j ∈ S) :
    (T.relabelAnnuli S l).label (.inr j) = l ⟨j, h⟩ := by
  simp [h]

/-- An annulus outside `S` keeps its label.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem label_relabelAnnuli_of_not_mem (T : RibbonTangle Lab) (S : Finset (Fin T.annuli))
    (l : S → Lab) (j : Fin T.annuli) (h : j ∉ S) :
    (T.relabelAnnuli S l).label (.inr j) = T.label (.inr j) := by
  simp [h]

/-- With no surgery annulus the tangle is unchanged.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem relabelAnnuli_empty (T : RibbonTangle Lab) (l : (∅ : Finset (Fin T.annuli)) → Lab) :
    T.relabelAnnuli ∅ l = T := by
  cases T
  simp only [RibbonTangle.relabelAnnuli, RibbonTangle.mk.injEq, heq_eq_eq, true_and, and_true]
  funext c
  rcases c with b | j <;> simp

/-- With one surgery annulus `j` this is the library's `RibbonTangle.relabel T j`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.4) and unnumbered (printed
p. 80; pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem relabelAnnuli_singleton (T : RibbonTangle Lab) (j : Fin T.annuli)
    (l : ({j} : Finset (Fin T.annuli)) → Lab) :
    T.relabelAnnuli {j} l = T.relabel j (l ⟨j, Finset.mem_singleton_self j⟩) := by
  cases T
  simp only [RibbonTangle.relabelAnnuli, RibbonTangle.relabel, RibbonTangle.mk.injEq,
    heq_eq_eq, true_and, and_true]
  funext c
  rcases c with b | k
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [h]

section Sum

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [Preadditive D] [HasBinaryBiproducts D]
  [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)]
  {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C] {Tang : RibbonTangleCategory D C}

omit [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)] in
/-- Equal tangles have the same value under `F` (their ends agree, so the values are compared as
morphisms between possibly different spellings of the same objects).

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem map_toHom_heq (F : RibbonTangleFunctor Tang) {T₁ T₂ : RibbonTangle D} (h : T₁ = T₂) :
    HEq (F.toFunctor.map (Tang.toHom T₁)) (F.toFunctor.map (Tang.toHom T₂)) := by
  subst h; rfl

/-- With no surgery ribbon, Walker's sum is the value of the tangle functor on the tangle itself:
one labelling (the empty one), of weight `1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem surgerySum_empty (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (T : RibbonTangle D) :
    F.surgerySum X T ∅ = F.toFunctor.map (Tang.toHom T) := by
  unfold RibbonTangleFunctor.surgerySum
  rw [finsum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  exact eq_of_heq (map_toHom_heq F (relabelAnnuli_empty T _))

/-- With one surgery ribbon `j`, Walker's sum is `X⁻¹` times the library's unlabelled loop on `j`,
`Σ_i d_i • F(T; j ↦ S_i)`: the weight of the label `i` is `d_i / X`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed pp. 78, 80;
pdf pp. 79, 81).
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
equation (85) (pdf p. 35).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem surgerySum_singleton (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (T : RibbonTangle D) (j : Fin T.annuli) :
    F.surgerySum X T {j} = X.1⁻¹ • RibbonCategory.unlabeledLoop ℂ
      (fun V => (F.toFunctor.map (Tang.toHom (T.relabel j V)) :
        F.toFunctor.obj (Tang.obj T.source) ⟶ F.toFunctor.obj (Tang.obj T.target))) := by
  unfold RibbonTangleFunctor.surgerySum RibbonCategory.unlabeledLoop
  rw [smul_finsum]
  rw [← finsum_comp_equiv (Equiv.funUnique ({j} : Finset (Fin T.annuli)) (SimpleClass D)).symm]
  refine finsum_congr fun i => ?_
  rw [smul_smul]
  congr 1
  · simp [div_eq_inv_mul]
  · exact eq_of_heq (map_toHom_heq F (relabelAnnuli_singleton T j _))

end Sum

/-- The radius `¼ + s/2` of the parallel `s` of the closed ribbon.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ribbonRadius (s : I) : ℝ := 1 / 4 + (s : ℝ) / 2

/-- The radius is positive.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_pos (s : I) : 0 < ribbonRadius s := by
  unfold ribbonRadius; linarith [s.2.1]

/-- The radius is at most `¾`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_le (s : I) : ribbonRadius s ≤ 3 / 4 := by
  unfold ribbonRadius; linarith [s.2.2]

/-- The radius determines the parallel.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonRadius_injective : Function.Injective ribbonRadius := fun s s' h => by
  unfold ribbonRadius at h; exact Subtype.ext (by linarith)

/-- The point `(z, s)` of the closed ribbon: the ellipse `x = ½ - r Re z`, `h = ½ - r Im z / 2`,
`r = ¼ + s/2`, in the plane `y = 0`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ribbonPoint (p : Circle × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - ribbonRadius p.2 * (p.1 : ℂ).re, 0, 1 / 2 - ribbonRadius p.2 * (p.1 : ℂ).im / 2)

/-- The closed ribbon's parametrisation is continuous.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem continuous_ribbonPoint : Continuous ribbonPoint := by
  have : Continuous ribbonRadius := by unfold ribbonRadius; fun_prop
  have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  unfold ribbonPoint; fun_prop

/-- A point of the unit circle has `Re² + Im² = 1`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  nlinarith [h]

/-- The closed ribbon's parametrisation is injective.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ribbonPoint_injective : Function.Injective ribbonPoint := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  simp only [ribbonPoint, Prod.mk.injEq] at h
  have hc : ribbonRadius s * (z : ℂ).re = ribbonRadius s' * (z' : ℂ).re := by linarith [h.1]
  have hs : ribbonRadius s * (z : ℂ).im = ribbonRadius s' * (z' : ℂ).im := by linarith [h.2.2]
  have h2 : ribbonRadius s ^ 2 = ribbonRadius s' ^ 2 := by
    have e1 := circle_re_sq_add_im_sq z; have e2 := circle_re_sq_add_im_sq z'
    calc ribbonRadius s ^ 2
        = (ribbonRadius s * (z : ℂ).re) ^ 2 + (ribbonRadius s * (z : ℂ).im) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
      _ = (ribbonRadius s' * (z' : ℂ).re) ^ 2 + (ribbonRadius s' * (z' : ℂ).im) ^ 2 := by
          rw [hc, hs]
      _ = ribbonRadius s' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
  have hr : ribbonRadius s = ribbonRadius s' := by
    nlinarith [ribbonRadius_pos s, ribbonRadius_pos s']
  rw [hr] at hc hs
  have hre := mul_left_cancel₀ (ribbonRadius_pos s').ne' hc
  have him := mul_left_cancel₀ (ribbonRadius_pos s').ne' hs
  exact Prod.ext (Subtype.ext (Complex.ext hre him)) (ribbonRadius_injective hr)

/-- A single annulus `g : S¹ × I → ℝ³` as the parametrisation of a tangle with one annulus.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def singleAnnulus (g : C(Circle × I, ℝ × ℝ × ℝ)) :
    C((Fin 0 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0) fun x => g x.2,
    continuous_sumElim.2 ⟨(Topology.IsEmbedding.of_subsingleton _).continuous,
      g.continuous.comp continuous_snd⟩⟩

/-- The one-annulus parametrisation of an injective map is injective.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem singleAnnulus_injective {g : C(Circle × I, ℝ × ℝ × ℝ)} (hg : Function.Injective g) :
    Function.Injective (singleAnnulus g) := by
  rintro (⟨j, -⟩ | ⟨b, p⟩) (⟨j', -⟩ | ⟨b', p'⟩) h
  · exact j.elim0
  · exact j.elim0
  · exact j'.elim0
  · have h' : g p = g p' := h
    rw [Subsingleton.elim b b', hg h']

/-- `|Im z| ≤ 1` on the unit circle.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem circle_abs_im_le_one (z : Circle) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le

/-- The ellipse of the closed ribbon read in the angle, on all of `ℝ × ℝ`:
`(θ, s) ↦ (½ - r cos θ, 0, ½ - r sin θ / 2)`, `r = ¼ + s/2`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def ellipseMap (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 4 + 1 / 2 * p.2) * Real.cos p.1, 0,
    1 / 2 - 1 / 2 * ((1 / 4 + 1 / 2 * p.2) * Real.sin p.1))

/-- The ellipse map is smooth.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem contDiff_ellipseMap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ellipseMap := by
  unfold ellipseMap; fun_prop

/-- The ellipse map is an immersion where its radius `¼ + s/2` does not vanish.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem injective_fderiv_ellipseMap (p : ℝ × ℝ) (hr0 : 1 / 4 + 1 / 2 * p.2 ≠ 0) :
    Function.Injective (fderiv ℝ ellipseMap p) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hr := (hsnd.const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)
  have he1 := (hr.mul hfst.cos).const_sub (1 / 2 : ℝ)
  have he3 := ((hr.mul hfst.sin).const_mul (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)
  have hE : HasFDerivAt ellipseMap _ p := he1.prodMk ((hasFDerivAt_const (0 : ℝ) p).prodMk he3)
  rw [hE.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e1 : -((1 / 4 + 1 / 2 * p.2) * (-Real.sin p.1 * v.1) +
      Real.cos p.1 * (1 / 2 * v.2)) = 0 := congrArg Prod.fst hv
  have e3 : -(1 / 2 * ((1 / 4 + 1 / 2 * p.2) * (Real.cos p.1 * v.1) +
      Real.sin p.1 * (1 / 2 * v.2))) = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hv
  have hsc := Real.sin_sq_add_cos_sq p.1
  have ha : (1 / 4 + 1 / 2 * p.2) * v.1 = 0 := by
    linear_combination Real.sin p.1 * e1 - 2 * Real.cos p.1 * e3 -
      (1 / 4 + 1 / 2 * p.2) * v.1 * hsc
  have hb : v.2 = 0 := by
    linear_combination -2 * Real.cos p.1 * e1 - 4 * Real.sin p.1 * e3 - v.2 * hsc
  exact Prod.ext ((mul_eq_zero.1 ha).resolve_left hr0) hb

/-- On the annulus the ellipse map read in the angle is the closed ribbon's parametrisation.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem ellipseMap_eq (θ : ℝ) (s : I) :
    ellipseMap (θ, (s : ℝ)) = ribbonPoint (Circle.exp θ, s) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
    simp only [ellipseMap, ribbonPoint, ribbonRadius, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- The closed ribbon (a zero-framed unknot): one annulus, an ellipse about `(½, 0, ½)` in the
front plane, labelled `a`; no band and no ends.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def unknotRibbon {Lab : Type w} (a : Lab) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := 1
  toFun := singleAnnulus ⟨ribbonPoint, continuous_ribbonPoint⟩
  isEmbedding := ((singleAnnulus _).continuous.isClosedEmbedding
    (singleAnnulus_injective ribbonPoint_injective)).isEmbedding
  smooth_band b := b.elim0
  smooth_annulus j :=
    ⟨ellipseMap, contDiff_ellipseMap, fun θ s => ellipseMap_eq θ s, fun θ s =>
      injective_fderiv_ellipseMap _ (ne_of_gt (by
        have := s.2.1
        show (0 : ℝ) < 1 / 4 + 1 / 2 * (s : ℝ)
        linarith))⟩
  label _ := a
  slot := Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0)
  slot_spec b := b.elim0
  mem_Icc x := by
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · show 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 ∈ Icc 0 1
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      constructor <;> nlinarith
  mem_Ioo x := by
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · left
      show 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 ∈ Ioo 0 1
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      constructor <;> nlinarith
  straight := by
    refine ⟨1 / 16, by norm_num, fun b => b.elim0, fun x hx => ?_⟩
    rcases x with ⟨j, -⟩ | ⟨b, z, s⟩
    · exact j.elim0
    · exfalso
      have hx' : 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 < 1 / 16 ∨
          1 - 1 / 16 < 1 / 2 - ribbonRadius s * (z : ℂ).im / 2 := hx
      have := ribbonRadius_pos s; have := ribbonRadius_le s
      have := abs_le.1 (circle_abs_im_le_one z)
      rcases hx' with h | h <;> nlinarith

/-- The one annulus of the closed ribbon.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 72;
pdf p. 73).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def unknotAnnulus {Lab : Type w} (a : Lab) : Fin (unknotRibbon a).annuli := ⟨0, Nat.one_pos⟩

/-- On the closed ribbon labelled `0`, relabelling its surgery annulus by `5` gives label `5`,
and relabelling no annulus keeps `0`: the relabelling acts on the annuli in `S` and only there.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 80;
pdf p. 81).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem unknotRibbon_relabelAnnuli_label :
    ((unknotRibbon (0 : ℕ)).relabelAnnuli {unknotAnnulus (0 : ℕ)} (fun _ => 5)).label
        (.inr (unknotAnnulus (0 : ℕ))) = 5 ∧
      ((unknotRibbon (0 : ℕ)).relabelAnnuli ∅ (fun _ => 5)).label
        (.inr (unknotAnnulus (0 : ℕ))) = 0 := by
  constructor
  · exact label_relabelAnnuli_of_mem _ _ _ _ (Finset.mem_singleton_self _)
  · exact label_relabelAnnuli_of_not_mem _ _ _ _ (Finset.notMem_empty _)

/-- Relabelling the one annulus of the closed ribbon labelled `a` by `V` gives the closed ribbon
labelled `V`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.4) (printed p. 74; pdf p. 75).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem unknotRibbon_relabel {Lab : Type w} (a V : Lab) :
    (unknotRibbon a).relabel (unknotAnnulus a) V = unknotRibbon V := by
  unfold RibbonTangle.relabel unknotRibbon
  congr 1
  funext c
  rcases c with b | j
  · exact b.elim0
  · have hj : j = unknotAnnulus a := Fin.ext (by
      have := j.2; change (j : ℕ) < 1 at this; change (j : ℕ) = 0; omega)
    subst hj
    simp

section Closed

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [Preadditive D] [HasBinaryBiproducts D]
  [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)]
  {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C] {Tang : RibbonTangleCategory D C}

/-- Walker's sum on the zero-framed unknot, its one annulus a surgery ribbon:
`[U] = X⁻¹ Σ_i d_i F(U; S_i)`, the unlabelled loop of the library divided by `X`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed pp. 78, 80;
pdf pp. 79, 81).
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
equation (85) (pdf p. 35).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem surgerySum_unknotRibbon (F : RibbonTangleFunctor Tang)
    (X : {X : ℂ // X ^ 2 = RibbonCategory.globalDim D}) (a : D) :
    F.surgerySum X (unknotRibbon a) Finset.univ = X.1⁻¹ • RibbonCategory.unlabeledLoop ℂ
      (fun V => (F.toFunctor.map (Tang.toHom (unknotRibbon V)) :
        F.toFunctor.obj (Tang.obj []) ⟶ F.toFunctor.obj (Tang.obj []))) := by
  have hu : (Finset.univ : Finset (Fin (unknotRibbon a).annuli)) = {unknotAnnulus a} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ =>
      Fin.ext (by have := x.2; change (x : ℕ) < 1 at this; change (x : ℕ) = 0; omega)⟩
  rw [hu, surgerySum_singleton]
  congr 1
  unfold RibbonCategory.unlabeledLoop
  refine finsum_congr fun i => ?_
  congr 1
  exact eq_of_heq (map_toHom_heq F (unknotRibbon_relabel a _))

end Closed

end SurgerySumCheck
