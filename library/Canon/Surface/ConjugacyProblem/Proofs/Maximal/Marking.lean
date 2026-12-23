/-
A multicurve is short in some marking.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeGenus
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.TorusChart
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.AnnulusRegion
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Count
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Sides
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Systole

/-!
# Markings in which a multicurve is short

Disjoint curves of a marked surface extend to a pants decomposition.  The sides of its pairs of
pants have short preimages under a homomorphism from the surface group onto the fundamental
group; read through the marking this homomorphism is an automorphism, so in the marking that it
gives every class of the multicurve has length at most a bound computable from the genus.

## Main definitions

* `NormalSurfaces.Conjugacy.markingBound`: the bound.

## Main results

* `NormalSurfaces.Conjugacy.Pants.exists_pantsDecomposition`: extension to a pants decomposition.
* `NormalSurfaces.Conjugacy.MarkedSurface.exists_marking`: the short marking.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- The length to which a multicurve of a closed surface of genus `G` is shortened. -/
def markingBound (G : ℕ) : ℕ :=
  4 ^ G * (6 * G)

theorem computable_markingBound : Computable markingBound := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (Primrec.nat_mul.comp (hpow.comp (Primrec.const 4) Primrec.id)
    (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id)).to_comp

namespace Pants

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [ConnectedSpace F] in
/-- Periodic coordinates in both variables exhibit a torus. -/
theorem nonempty_homeomorph_torus {K : ℝ × ℝ → F} (hK : IsTorusChart K) :
    Nonempty (F ≃ₜ Circle × Circle) := by
  let q : ℝ × ℝ → Circle × Circle := fun p =>
    (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))
  have hq : ∀ {p p' : ℝ × ℝ}, q p = q p' ↔ ∃ a c : ℤ, p = (p'.1 + a, p'.2 + c) := by
    intro p p'
    simp only [q, Circle.exp_eq_exp, Prod.ext_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, c, hc⟩
      exact ⟨a, c, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · rintro ⟨a, c, ha, hc⟩
      exact ⟨⟨a, by rw [ha]; ring⟩, c, by rw [hc]; ring⟩
  let g : F → Circle × Circle := fun x => q (surjInv hK.surjective x)
  have hg : ∀ p, g (K p) = q p := fun p => by
    obtain ⟨a, c, h⟩ := hK.injective_mod _ p (surjInv_eq hK.surjective (K p))
    exact (hq.2 ⟨a, c, h⟩).symm
  have hcont : Continuous g := by
    refine (hK.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isQuotientMap
      hK.contMDiff.continuous hK.surjective).continuous_iff.2 ?_
    rw [show g ∘ K = q from funext hg]
    fun_prop
  have hinj : Injective g := fun x y h => by
    obtain ⟨p, rfl⟩ := hK.surjective x
    obtain ⟨p', rfl⟩ := hK.surjective y
    rw [hg, hg] at h
    obtain ⟨a, c, rfl⟩ := hq.1 h
    exact hK.apply_add a c p'.1 p'.2
  have hsur : Surjective g := fun z => by
    obtain ⟨x, hx⟩ := Circle.exp_surjective z.1
    obtain ⟨y, hy⟩ := Circle.exp_surjective z.2
    refine ⟨K (x / (2 * Real.pi), y / (2 * Real.pi)), ?_⟩
    rw [hg]
    refine Prod.ext ?_ ?_ <;> simp only [q]
    · rw [mul_div_cancel₀ _ (by positivity), hx]
    · rw [mul_div_cancel₀ _ (by positivity), hy]
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsur⟩)⟩

/-- A pants decomposition of a surface of genus at least two has more than one curve. -/
theorem numComponents_ne_one {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition)
    (o : ManifoldOrientation (𝓡 2) F) {g : ℕ} (hg : IsOfType F g 0 0) (h2 : 2 ≤ g) :
    P.numComponents ≠ 1 := by
  intro hn
  obtain ⟨b, hb, -⟩ := P.exists_bands o
  obtain ⟨K, hK, -⟩ := hP.exists_torusChart o hn (i := ⟨0, by omega⟩) (hb _).1 (hb _).2
  obtain ⟨e⟩ := nonempty_homeomorph_torus hK
  have := (hg.of_homeomorph e).genus_unique Surface.isOfType_torus
  omega

/-- **Extension to a pants decomposition.** Disjoint curves, none bounding a disc and no two
cobounding an annulus, are among the curves of a pants decomposition. -/
theorem exists_pantsDecomposition (o : ManifoldOrientation (𝓡 2) F) {g : ℕ}
    (hχ : HasEulerChar F (2 - 2 * (g : ℤ))) {n : ℕ} (d : Fin n → SimpleClosedCurve (𝓡 2) F)
    (hd : ∀ i, ¬ (d i).BoundsDisc) (hdd : Pairwise fun i j => Disjoint (d i).range (d j).range)
    (hda : Pairwise fun i j => ¬ (d i).CoboundAnnulus (d j)) :
    ∃ P : SimpleDiagram (𝓡 2) F, P.IsPantsDecomposition ∧ ∀ i, ∃ j, P.component j = d i := by
  classical
  let Q : ℕ → Prop := fun k => ∃ c : Fin k → SimpleClosedCurve (𝓡 2) F,
    (∀ i, ¬ (c i).BoundsDisc) ∧ (Pairwise fun i j => Disjoint (c i).range (c j).range) ∧
      (Pairwise fun i j => ¬ (c i).CoboundAnnulus (c j)) ∧ ∀ i, ∃ j, c j = d i
  have hle : ∀ k, Q k → k ≤ max 1 (3 * g - 3) := fun k ⟨c, h1, h2, h3, _⟩ => by
    simpa using (SimpleDiagram.finite_of_pairwise o hχ c h1 h2 h3).2
  have hQn : Q n := ⟨d, hd, hdd, hda, fun i => ⟨i, rfl⟩⟩
  set k := Nat.findGreatest Q (max 1 (3 * g - 3))
  obtain ⟨c, hc, hcd, hca, hcover⟩ : Q k := Nat.findGreatest_spec (hle n hQn) hQn
  let P : SimpleDiagram (𝓡 2) F :=
    { numComponents := k
      component := c
      disjoint := hcd
      not_boundsDisc := hc }
  refine ⟨P, ⟨finrank_euclideanSpace_fin, hca, fun γ hdis => ?_⟩, hcover⟩
  by_contra hno
  rw [not_or, not_exists] at hno
  have hj : ∀ i, Disjoint γ.range (c i).range := fun i =>
    hdis.mono_right (subset_iUnion (fun j => (c j).range) i)
  have hnext : Q (k + 1) := by
    refine ⟨Fin.cons γ c, Fin.cases hno.1 hc, ?_, ?_, fun i => ?_⟩
    · intro a b hab
      induction a using Fin.cases <;> induction b using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [absurd rfl hab, hj _, (hj _).symm, hcd fun h => hab (congrArg Fin.succ h)]
    · intro a b hab
      induction a using Fin.cases <;> induction b using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [absurd rfl hab, hno.2 _,
        fun h => hno.2 _ (_root_.Surface.CoboundAnnulus.symm h),
        hca fun h => hab (congrArg Fin.succ h)]
    · obtain ⟨j, hj⟩ := hcover i
      exact ⟨j.succ, by rw [Fin.cons_succ, hj]⟩
  exact (Nat.le_findGreatest (hle _ hnext) hnext).not_gt (Nat.lt_succ_self k)

end Pants

namespace MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

/-- A curve of a marked surface represents the transport round it. -/
theorem loopRepresents_transport (γ : SimpleClosedCurve (𝓡 2) M.carrier)
    (ℓ : Path (γ.toFun 0) (γ.toFun 0)) (hℓ : ∀ t, ℓ t = γ.toFun t) :
    LoopRepresents γ.toFun ((UniversalCover.pathTransport M.base).toFun ℓ).unop := by
  refine ⟨ℓ, PathConnectedSpace.somePath M.base (γ.toFun 0), hℓ, ?_⟩
  rw [UniversalCover.pathTransport_apply, MulOpposite.unop_op, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- **A multicurve is short in some marking.** -/
theorem exists_marking (F₀ : Finset M.Curve) {C : Finset M.Curve}
    (hC : (M.curveData F₀).IsMulti C) :
    ∃ m, ∀ c ∈ C, (M.curveData F₀).len m c ≤ markingBound G := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  have h2 := M.two_le
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  obtain ⟨γ, hγ, hcar⟩ := M.exists_minimalFamily_carries (fun c : C => c.1)
  set e := (Fintype.equivFin C).symm
  let d : Fin (Fintype.card C) → SimpleClosedCurve (𝓡 2) M.carrier := fun i => γ (e i)
  have hdisc : ∀ i, ¬ (d i).BoundsDisc := fun i hb => by
    obtain ⟨z, hz⟩ := Surface.BoundsDisk.exists_loopHomotopic_const
      (show BoundsDisk (d i).range from hb) (d i).contMDiff_toFun.continuous (d i).periodic
      fun t => mem_range_self t
    exact (hcar (e i)).not_null z hz
  have hdd : Pairwise fun i j => Disjoint (d i).range (d j).range := fun i j hij => by
    have h0 : M.inter (e i).1 (e j).1 = 0 := hC _ (e i).2 _ (e j).2
    have hne' := e.injective.ne hij
    rw [inter_eq_ncard (hcar _) (hcar _) (hγ.transverse hne') (hγ.minimal hne'),
      ncard_eq_zero (finite_inter_range o (hγ.transverse hne'))] at h0
    exact disjoint_iff_inter_eq_empty.2 h0
  have hχ : HasEulerChar M.carrier (2 - 2 * (G : ℤ)) := by simpa using M.isOfType.hasEulerChar
  obtain ⟨P, hP, hPd⟩ := Pants.exists_pantsDecomposition o hχ d hdisc hdd fun i j hij h => by
    have hh := isHomotopicTo_of_coboundAnnulus o (hdisc i) (hdisc j) (hdd hij) h
    exact hij (e.injective (Subtype.ext (Subtype.ext
      (((hcar (e i)).of_isHomotopicTo hh.symm).unique (hcar (e j))))))
  have hn : 1 < P.numComponents := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨j, -⟩ := hPd (e.symm ⟨c, hc⟩)
    have := Pants.numComponents_ne_one hP o M.isOfType h2
    have := j.pos
    omega
  obtain ⟨b, hb, hbd⟩ := P.exists_bands o
  obtain ⟨b', hb', hbd', -, -, m, Cs, hCs⟩ := hP.exists_pantsCharts o hn hb hbd
  have hm : m + 2 ≤ 2 * G := by
    have h3 := Pants.card_charts hb' hbd' hCs
    have hle := SimpleDiagram.IsPrimitive.two_mul_numComponents_le hP.2.1 o hn hχ
    omega
  obtain ⟨R, hconn, hgen, hcore⟩ := Pants.exists_pantsRelations o hb' hbd' hCs
    (UniversalCover.pathTransport M.base) M.base exists_pathTransport_eq
  have hm0 : 0 < m := by
    have h3 := Pants.card_charts hb' hbd' hCs
    omega
  obtain ⟨f, hf, hshort⟩ := R.exists_surjective (hconn ⟨0, hm0⟩) hm
    fun T g _ hX hτ => hgen T g hX hτ
  let φ : MulAut (SurfaceGroup G) := MulEquiv.ofBijective (M.marking.symm.toMonoidHom.comp f)
    (surfaceGroup_bijective_of_surjective (M.marking.symm.surjective.comp hf))
  refine ⟨φ, fun c hc => ?_⟩
  obtain ⟨j, hj⟩ := hPd (e.symm ⟨c, hc⟩)
  have hcj : M.Carries (P.component j) c.1 := by
    have h := hcar (e (e.symm ⟨c, hc⟩))
    simp only [d, Equiv.apply_symm_apply] at hj h
    exact hj ▸ h
  obtain ⟨x, -, hx, hrep⟩ := hcj
  let ℓ : Path ((P.component j).toFun 0) ((P.component j).toFun 0) :=
    { toFun := fun t => (P.component j).toFun t
      continuous_toFun := (P.component j).contMDiff_toFun.continuous.comp continuous_subtype_val
      source' := rfl
      target' := show (P.component j).toFun 1 = _ by simpa using (P.component j).periodic 0 }
  set t := (UniversalCover.pathTransport M.base).toFun ℓ
  have hxt : IsConj (M.marking x) t := by
    obtain ⟨z, hz⟩ := isConj_iff.1
      (hrep.isConj (M.loopRepresents_transport (P.component j) ℓ fun _ => rfl))
    refine isConj_iff.2 ⟨MulOpposite.op z⁻¹, MulOpposite.unop_injective ?_⟩
    simpa [elt, mul_assoc] using hz
  obtain ⟨k, hk⟩ := hcore j ℓ fun _ => rfl
  obtain ⟨u, hu, huk⟩ := hshort k
  have hφu : M.marking (φ u) = f u := M.marking.apply_symm_apply _
  show classLength (φ⁻¹ • c).1 ≤ _
  rw [coe_smul, ← hx]
  refine classLength_le_iff.2 ⟨u, ?_, hu⟩
  rw [eq_inv_smul_iff, smul_elementClass, elementClass_eq_iff]
  rcases hk with hk | hk
  · refine .inl (M.isConj_elt_iff.1 ?_)
    obtain ⟨z, hz⟩ := isConj_iff.1 (huk.trans (hk.symm.trans hxt.symm))
    refine isConj_iff.2 ⟨(MulOpposite.unop z)⁻¹, ?_⟩
    have := congrArg MulOpposite.unop hz
    simpa [elt, hφu, mul_assoc] using this
  · refine .inr (M.isConj_elt_iff.1 ?_)
    obtain ⟨z, hz⟩ := isConj_iff.1 (huk.trans (isConj_inv_iff.1
      (show IsConj (R.x k)⁻¹ (M.marking x⁻¹)⁻¹ by
        simpa using hk.symm.trans hxt.symm)))
    refine isConj_iff.2 ⟨(MulOpposite.unop z)⁻¹, ?_⟩
    have := congrArg MulOpposite.unop hz
    simpa [elt, hφu, mul_assoc] using this

end MarkedSurface

end NormalSurfaces.Conjugacy

end
