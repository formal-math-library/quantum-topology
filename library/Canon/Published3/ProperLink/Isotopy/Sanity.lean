/-
Tests for `Canon.Published3.ProperLink.Isotopy`: isotopy of links with arcs.
-/
import Canon.Published3.ProperLink.Isotopy
import Canon.Lemmas.Links3.ProperLink.Ambient
import Canon.Lemmas.Links3.ProperLink.AnnulusArc
import Canon.Knot.Standard
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.StringLinkLoop
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Topology.Knot.Isotopy

namespace Published3.ProperLink.Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- Isotopy relative to the end points is an equivalence relation on the links of a pattern. -/
theorem equivalence_isotopic :
    Equivalence (Isotopic (I := I) (M := M) (P := P) (c := c)) :=
  isotopic_equivalence

/-- Any two members of a smooth isotopy are isotopic: it does not matter that the two links sit
at the times `0` and `1`. -/
theorem isotopic_members (F : ℝ → Clasper.Link I M P c) (hF : IsIsotopy F) (s t : ℝ) :
    Isotopic (F s) (F t) :=
  ⟨fun u => F (s + u * (t - s)),
    hF.comp (φ := fun u => s + u * (t - s)) (contDiff_const.add (contDiff_id.mul contDiff_const)),
    by simp, by simp⟩

/-- An isotopy does not move the end points of the arcs. -/
theorem endPoint_isotopy (F : ℝ → Clasper.Link I M P c) (t : ℝ) (e : Fin a × Bool) :
    (F t).endPoint e = P e :=
  (F t).endPoint_eq e

/-- An isotopy moves each point of each arc along a continuous path. -/
theorem continuous_trace (F : ℝ → Clasper.Link I M P c) (hF : IsIsotopy F) (i : Fin a)
    (t : Set.Icc (0 : ℝ) 1) : Continuous fun u => (F u).arc i t :=
  (hF.contMDiff_arc i).continuous.comp (continuous_id.prodMk continuous_const)

/-- Links that are related by an ambient isotopy relative to the end points are isotopic. -/
theorem isotopic_of_ambient (γ γ' : Clasper.Link I M P c) (h : γ.Equivalent γ') :
    Isotopic γ γ' :=
  isotopic_of_equivalent h

/-- The circles of isotopic links are isotopic as closed links. -/
theorem isotopicB_of_isotopic (γ γ' : Clasper.Link I M P c) (h : Isotopic γ γ') :
    γ.toLink.IsotopicB γ'.toLink :=
  h.isotopicB_toLink

/-- For links without arcs in a manifold without boundary this is isotopy of closed links. -/
theorem isotopic_iff_closed [BoundarylessManifold I M] (P : Fin 0 × Bool → M)
    (γ γ' : Clasper.Link I M P c) : Isotopic γ γ' ↔ γ.toLink.IsotopicB γ'.toLink :=
  isotopic_iff_isotopicB

end General

/-! ### Arcs in the annulus -/

/-- Two arcs of the annulus that pass at every height through points of given angles are isotopic
relative to their end points exactly when their angles increase by the same amount from the bottom
to the top. -/
theorem isotopic_iff_angle_sub_eq (γ γ' : Clasper.Link ((𝓡 1).prod (𝓡∂ 1)) Annulus annulusEnds 0)
    {b b' : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (hγ : ∀ s : Set.Icc (0 : ℝ) 1, γ.arc 0 s = (Circle.exp (b s), s))
    (hγ' : ∀ s : Set.Icc (0 : ℝ) 1, γ'.arc 0 s = (Circle.exp (b' s), s)) :
    Isotopic γ γ' ↔ b 1 - b 0 = b' 1 - b' 0 := by
  have he0 : Circle.exp (b 0) = 1 := congrArg Prod.fst ((hγ 0).symm.trans (γ.arc_zero 0))
  have he1 : Circle.exp (b 1) = 1 := congrArg Prod.fst ((hγ 1).symm.trans (γ.arc_one 0))
  have he0' : Circle.exp (b' 0) = 1 := congrArg Prod.fst ((hγ' 0).symm.trans (γ'.arc_zero 0))
  constructor
  · rintro ⟨F, hF, rfl, rfl⟩
    have hc : Continuous fun p : ℝ × ℝ =>
        ((F p.1).arc 0 (Set.projIcc 0 1 zero_le_one p.2)).1 :=
      continuous_fst.comp ((hF.contMDiff_arc 0).continuous.comp
        (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)))
    have key := Circle.angle_sub_eq_of_homotopy_rel hc (β := fun s => b (Set.projIcc 0 1
        zero_le_one s)) (β' := fun s => b' (Set.projIcc 0 1 zero_le_one s))
      (fun t => by
        have h : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
        simp only [h, (F _).arc_zero])
      (fun t => by
        have h : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
        simp only [h, (F _).arc_one])
      (hb.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
      (hb'.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
      (fun s => by simp only [hγ]) (fun s => by simp only [hγ'])
    simpa using key
  · intro h
    -- the angles move along straight segments
    have hφ : ∀ u : ℝ, ContDiff ℝ ∞ fun s => b s + u * (b' s - b s - (b' 0 - b 0)) := fun u =>
      hb.add (contDiff_const.mul ((hb'.sub hb).sub contDiff_const))
    refine ⟨fun u => angleArc (fun s => b s + u * (b' s - b s - (b' 0 - b 0))) (hφ u) ?_ ?_,
      ⟨fun i => ?_, fun j => j.elim0⟩, ?_, ?_⟩
    · simpa using he0
    · have h1 : b' 1 - b 1 - (b' 0 - b 0) = 0 := by linarith
      simpa [h1] using he1
    · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 + p.1 * (b' p.2 - b p.2 - (b' 0 - b 0)) :=
        (hb.comp contDiff_snd).add (contDiff_fst.mul
          (((hb'.comp contDiff_snd).sub (hb.comp contDiff_snd)).sub contDiff_const))
      exact (contMDiff_circleExp.comp (h2.contMDiff.comp (contMDiff_fst.prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)))).prodMk contMDiff_snd
    · refine Clasper.Link.ext (fun i s => ?_) fun j => j.elim0
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [angleArc_arc, hγ]
      simp
    · refine Clasper.Link.ext (fun i s => ?_) fun j => j.elim0
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [angleArc_arc, hγ']
      refine Prod.ext ?_ rfl
      have h3 : b (s : ℝ) + 1 * (b' s - b s - (b' 0 - b 0)) = b' s - (b' 0 - b 0) := by ring
      change Circle.exp (b (s : ℝ) + 1 * (b' s - b s - (b' 0 - b 0))) = Circle.exp (b' s)
      rw [h3, Circle.exp_sub, Circle.exp_sub, he0, he0', div_one, div_one]

/-- The arcs that turn `m` and `n` times around the annulus are isotopic relative to their end
points only if `m = n`. -/
theorem isotopic_turnArc_iff (m n : ℤ) : Isotopic (turnArc m) (turnArc n) ↔ m = n := by
  rw [isotopic_iff_angle_sub_eq (turnArc m) (turnArc n)
    (b := fun s => 2 * Real.pi * m * s) (b' := fun s => 2 * Real.pi * n * s)
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id)
    (fun _ => rfl) (fun _ => rfl)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * (n : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpi h1
  · rintro rfl
    rfl

/-- The radial segment of the annulus is not isotopic, relative to its end points, to the arc that
turns once around. -/
theorem not_isotopic_turnArc_zero_one : ¬ Isotopic (turnArc 0) (turnArc 1) := by
  rw [isotopic_turnArc_iff]
  exact zero_ne_one

/-- The radial segment of the annulus is isotopic to the arc that leaves it by the angle
`s * (1 - s)` at the height `s`. -/
theorem isotopic_turnArc_zero_bump :
    Isotopic (turnArc 0) (angleArc (fun s => s * (1 - s))
      (contDiff_id.mul (contDiff_const.sub contDiff_id)) (by simp) (by simp)) := by
  rw [isotopic_iff_angle_sub_eq (turnArc 0) _
    (b := fun s => 2 * Real.pi * (0 : ℤ) * s) (b' := fun s => s * (1 - s))
    (contDiff_const.mul contDiff_id) (contDiff_id.mul (contDiff_const.sub contDiff_id))
    (fun _ => rfl) (fun _ => rfl)]
  simp

/-! ### Closed links in space -/

/-- The trefoil is not isotopic to the plane circle. -/
theorem not_isotopic_leftTrefoil_unknot (P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ¬ Isotopic (Clasper.Link.ofLink (P := P) Knot.leftTrefoil) (Clasper.Link.ofLink Knot.unknot) :=
  fun h => Knot.not_isotopic_leftTrefoil_unknot h.isotopicB_toLink

/-- The figure-eight knot is isotopic to its mirror image. -/
theorem isotopic_figureEight_mirror (P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    Isotopic (Clasper.Link.ofLink (P := P) Knot.figureEight)
      (Clasper.Link.ofLink Knot.figureEight.mirror) :=
  isotopic_iff_isotopicB.2 Knot.figureEight_isotopic_mirror

/-! ### Curves in space and string links -/

open Clasper Set

/-- For knots of `ℝ³` the smooth isotopies are the smooth families of circles. -/
theorem isIsotopy_iff_isSmoothCircleFamily {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (γ : ℝ → Clasper.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1)
    {F : ℝ → Circle → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ s t, F s (Circle.exp t) = (γ s).toLink 0 t) :
    IsIsotopy γ ↔ IsSmoothCircleFamily univ F := by
  have key : IsIsotopy γ ↔ ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : ℝ × ℝ => (γ p.1).toLink j p.2 :=
    ⟨fun h => h.contMDiff_circle, fun h => ⟨fun i => i.elim0, h⟩⟩
  simp only [key, IsSmoothCircleFamily, hF, ordConnected_univ, true_and, univ_prod_univ,
    contDiffOn_univ, Fin.forall_fin_one]
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

section StringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- An isotopy of string links in vertical position is a smooth isotopy. -/
theorem isIsotopy_toStringLink [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {x : Fin n ↪ I.interior S} {Γ : ℝ → VerticalStringLink I x}
    (h : VerticalStringLink.IsIsotopy Γ) : IsIsotopy fun s => (Γ s).toStringLink := by
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : ℝ × unitInterval => (p.1, (p.2 : ℝ)) :=
    contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact ⟨fun i => ((h.2.1 i).comp hv).prodMk (contMDiffOn_projIcc.comp_contMDiff
    ((h.2.2 i).contMDiff.comp hv) fun p => (Γ p.1).height_mem_Icc i p.2.2), fun j => j.elim0⟩

/-- Along a smooth isotopy of string links the loop that an arc traces in the surface moves by a
homotopy. -/
theorem arcLoop_homotopic {x : Fin n → S} {γ : ℝ → StringLink I x} (h : IsIsotopy γ) (i : Fin n) :
    (StringLink.arcLoop (γ 0) i).Homotopic (StringLink.arcLoop (γ 1) i) := by
  refine ⟨{ toFun := fun p => ((γ p.1).arc i p.2).1
            continuous_toFun := continuous_fst.comp ((h.contMDiff_arc i).continuous.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · simp [StringLink.arcLoop_apply]
  · simp [StringLink.arcLoop_apply]
  · rcases ht with rfl | rfl
    · exact (congrArg Prod.fst ((γ s).arc_zero i)).trans (congrArg Prod.fst ((γ 0).arc_zero i)).symm
    · exact (congrArg Prod.fst ((γ s).arc_one i)).trans (congrArg Prod.fst ((γ 0).arc_one i)).symm

end StringLink

/-- No smooth isotopy joins the trivial string link of the thickened torus to the one whose strand
turns once around the torus. -/
theorem not_isIsotopy_of_aroundTorus {x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)}
    {γ : ℝ → StringLink ((𝓡 1).prod (𝓡 1)) fun i => (x i : Circle × Circle)}
    (h0 : γ 0 = (VerticalStringLink.trivial x).toStringLink)
    (h1 : γ 1 = (VerticalStringLink.aroundTorus x).toStringLink) : ¬ IsIsotopy γ := by
  intro h
  have key := arcLoop_homotopic h 0
  rw [h0, h1] at key
  let q : Path (x 0 : Circle × Circle) (x 0) :=
    { toFun := fun t =>
        ((x 0 : Circle × Circle).1 * Circle.exp (2 * Real.pi * t), (x 0 : Circle × Circle).2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine Path.not_homotopic_refl_of_circle_exp q
    ⟨fun p => (x 0 : Circle × Circle).1⁻¹ * p.1, by fun_prop⟩ (fun t => by simp [q]) ?_
  have hr : Continuous fun t : unitInterval =>
      (⟨TorusStrand.ramp t, TorusStrand.ramp_nonneg _, TorusStrand.ramp_le_one _⟩ : unitInterval) :=
    (TorusStrand.contDiff_ramp.continuous.comp continuous_subtype_val).subtype_mk _
  exact Path.Homotopic.trans ⟨Path.Homotopy.reparam q _ hr
    (Subtype.ext (TorusStrand.ramp_of_le (by norm_num)))
    (Subtype.ext (TorusStrand.ramp_of_ge (by norm_num)))⟩ key.symm

end Published3.ProperLink.Sanity
