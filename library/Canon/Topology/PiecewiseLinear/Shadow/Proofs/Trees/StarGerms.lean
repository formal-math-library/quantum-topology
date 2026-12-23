/-
The product of a star of half lines with a line.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.StarCharts
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Graphs
import Mathlib.Algebra.Polynomial.Roots

/-!
# A star of at most three half lines, times a line

Near a point where a set of `ℝ³` is a star of one, two or three half lines, its product with a
line is, up to a PL homeomorphism of `ℝ⁴`, a half plane, a plane or three half planes along a line.
The star is sheared so that it projects injectively to the plane of the first two coordinates:
the direction of projection `(s, s², 1)` is outside the span of any two of the directions for all
but finitely many `s`.

## Main result

* `HandleCalculus.Shadow.IsStarAt.exists_hasGerm`.
-/

noncomputable section

open Set Function Topology Filter SpineModel

namespace HandleCalculus.Shadow

/-- The curve `s ↦ (s, s², 1)` meets a proper subspace in finitely many points. -/
theorem finite_setOf_moment_mem {P : Submodule ℝ (Fin 3 → ℝ)} (hP : P ≠ ⊤) :
    {s : ℝ | ![s, s ^ 2, 1] ∈ P}.Finite := by
  classical
  obtain ⟨f, hf, hfP⟩ := P.exists_le_ker_of_lt_top hP.lt_top
  have hexp : ∀ q : Fin 3 → ℝ,
      f q = q 0 * f (Pi.single 0 1) + q 1 * f (Pi.single 1 1) + q 2 * f (Pi.single 2 1) := by
    intro q
    conv_lhs => rw [pi_eq_sum_univ' q]
    simp [Fin.sum_univ_three]
  set p : Polynomial ℝ := .C (f (Pi.single 1 1)) * .X ^ 2 + .C (f (Pi.single 0 1)) * .X +
    .C (f (Pi.single 2 1)) with hp
  have hne : p ≠ 0 := by
    intro h0
    have h2 := congrArg (fun r => Polynomial.coeff r 2) h0
    have h1 := congrArg (fun r => Polynomial.coeff r 1) h0
    have h0' := congrArg (fun r => Polynomial.coeff r 0) h0
    simp [hp, Polynomial.coeff_C] at h0' h1 h2
    exact hf (LinearMap.ext fun q => by simp [hexp q, h0', h1, h2])
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun s hs => ?_
  have h := LinearMap.mem_ker.1 (hfP hs)
  rw [hexp] at h
  simp [hp] at h ⊢
  linarith

/-- The coordinates along the direction `(s, s², 1)` of projection. -/
def shearedCoords (s : ℝ) (q : Fin 3 → ℝ) : (ℝ × ℝ) × ℝ := ((q 0 - s * q 2, q 1 - s ^ 2 * q 2), q 2)

/-- For all but finitely many `s` no two directions project to one direction, none to zero. -/
theorem exists_shearedCoords_separates {D : Finset (Fin 3 → ℝ)}
    (hD : IsRadialBase 0 (D : Set (Fin 3 → ℝ))) :
    ∃ s : ℝ, (∀ δ ∈ D, (shearedCoords s δ).1 ≠ 0) ∧
      ∀ δ ∈ D, ∀ δ' ∈ D, δ ≠ δ' → ∀ t : ℝ, 0 < t →
        (shearedCoords s δ').1 ≠ t • (shearedCoords s δ).1 := by
  classical
  have hfin : (⋃ δ ∈ D, ⋃ δ' ∈ D,
      {s : ℝ | ![s, s ^ 2, 1] ∈ Submodule.span ℝ ({δ, δ'} : Set (Fin 3 → ℝ))}).Finite := by
    refine D.finite_toSet.biUnion fun δ _ => D.finite_toSet.biUnion fun δ' _ =>
      finite_setOf_moment_mem fun h => ?_
    have h3 : Set.finrank ℝ (({δ, δ'} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ≤ _ :=
      finrank_span_finset_le_card _
    rw [Finset.coe_insert, Finset.coe_singleton, Set.finrank, h, finrank_top,
      Module.finrank_fin_fun] at h3
    have := Finset.card_le_two (a := δ) (b := δ')
    omega
  obtain ⟨s, hs⟩ := hfin.infinite_compl.nonempty
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hs
  have key : ∀ w : Fin 3 → ℝ, w ≠ 0 → (shearedCoords s w).1 = 0 →
      ∀ P : Submodule ℝ (Fin 3 → ℝ), w ∈ P → ![s, s ^ 2, 1] ∈ P := by
    intro w hw h0 P hwP
    simp only [shearedCoords, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at h0
    have hw2 : w 2 ≠ 0 := fun h2 => hw (by ext i; fin_cases i <;> simp [h0, h2])
    have : (w 2)⁻¹ • w = ![s, s ^ 2, 1] := by
      ext i; fin_cases i <;> simp [h0, hw2] <;> field_simp
    exact this ▸ P.smul_mem _ hwP
  refine ⟨s, fun δ hδ h0 => hs δ hδ δ hδ (key δ (fun h => hD.1 (h ▸ hδ)) h0 _
    (Submodule.subset_span (mem_insert _ _))), fun δ hδ δ' hδ' hne t ht he => ?_⟩
  refine hs δ hδ δ' hδ' (key (δ' - t • δ) (sub_ne_zero.2 fun h => hne ?_) ?_ _
    (Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))))
  · exact (hD.2 δ hδ δ' hδ' t ht (by simpa using h)).symm
  · simp only [shearedCoords, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he
    simp only [shearedCoords, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Pi.sub_apply,
      Pi.smul_apply,
      smul_eq_mul]
    exact ⟨by linarith [he.1], by linarith [he.2]⟩

/-- The shearedCoords keeps stars. -/
theorem shearedCoords_mem_star_iff (s : ℝ) (x q : Fin 3 → ℝ) (D : Set (Fin 3 → ℝ)) :
    shearedCoords s q ∈ star (shearedCoords s x) (shearedCoords s '' D) ↔ q ∈ rayStar x D := by
  simp only [star, rayStar, exists_mem_image, mem_ofPred_eq]
  refine exists_congr fun δ => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simp only [shearedCoords, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd,
      smul_eq_mul] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    ext i
    fin_cases i <;> simp
    · linear_combination h0 + s * h2
    · linear_combination h1 + s ^ 2 * h2
    · exact h2
  · subst h
    simp only [shearedCoords, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd,
      smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    exact ⟨⟨by ring, by ring⟩, trivial⟩

/-- A set whose star has a chart in tilted coordinates has, times a line, the germ of the sheet
over the normal form. -/
theorem IsStarAt.hasGerm_of_isStarChart {G : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {D : Finset (Fin 3 → ℝ)} (h : IsStarAt G x D) {s : ℝ} {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)}
    {κ : ℝ × ℝ → ℝ} {G' : Set (ℝ × ℝ)} {C : Set (Fin 3 → ℝ)}
    (hc : IsStarChart (shearedCoords s x) (shearedCoords s '' (D : Set (Fin 3 → ℝ))) φ κ G')
    (hG : HasGerm (sheet G') 0 C) :
    HasGerm {y : Fin 4 → ℝ | Fin.init y ∈ G} (Fin.snoc x 0) C := by
  set e₀ : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) := (shearCoord 0 (fun y => (-s) * y 2) (by simp)).trans
    (shearCoord 1 (fun y => (-s ^ 2) * y 2) (by simp)) with he₀
  have h0 : ∀ y, e₀ y = ![y 0 - s * y 2, y 1 - s ^ 2 * y 2, y 2, y 3] := fun y => by
    ext i
    fin_cases i <;> simp [he₀] <;> ring
  have hpl : IsPLAut e₀ :=
    (isPLAut_shearCoord 0 (by simp)
      (Canon.Ends.isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_coord 2))).trans
    (isPLAut_shearCoord 1 (by simp)
      (Canon.Ends.isPiecewiseAffineOn_const_mul _ (isPiecewiseAffineOn_coord 2)))
  set x₄ : Fin 4 → ℝ := e₀ (Fin.snoc x 0)
  refine HasGerm.comap (Y := sheet G')
    (hpl.trans (isPLAut_graphChart x₄ hc.isPlaneAut hc.height_pa))
    (by rwa [Equiv.trans_apply, graphChart_self x₄ hc.isPlaneAut hc.height_zero]) ?_
  have hcont : Continuous fun y : Fin 4 → ℝ => (Fin.init y : Fin 3 → ℝ) :=
    continuous_pi fun i => continuous_apply (Fin.castSucc i)
  filter_upwards [(hcont.tendsto' (Fin.snoc x 0) x (Fin.init_snoc _ _)).eventually h.2] with y hy
  rw [hy, ← shearedCoords_mem_star_iff s, hc.mem_iff, Equiv.trans_apply, sheet,
    mem_ofPred_eq, graphChart_apply, h0]
  have e0 : (Fin.snoc x 0 : Fin 4 → ℝ) 0 = x 0 := Fin.snoc_castSucc (i := 0) ..
  have e1 : (Fin.snoc x 0 : Fin 4 → ℝ) 1 = x 1 := Fin.snoc_castSucc (i := 1) ..
  have e2 : (Fin.snoc x 0 : Fin 4 → ℝ) 2 = x 2 := Fin.snoc_castSucc (i := 2) ..
  simp only [x₄, h0, planePos, shearedCoords, init_eq, e0, e1, e2, Prod.mk_sub_mk, Matrix.cons_val,
    sub_eq_iff_eq_add', Prod.mk.eta, add_zero]

/-- A star of one, two or three half lines times a line is a half plane, a plane or three half
planes along a line, a half plane only for one. -/
theorem IsStarAt.exists_hasGerm {G : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {D : Finset (Fin 3 → ℝ)}
    (h : IsStarAt G x D) (hne : D.Nonempty) (h3 : D.card ≤ 3) :
    ∃ C m, (m = disc ∨ (m = halfDisc ∧ D.card = 1) ∨ m = tripleLine) ∧ ModelCone C m ∧
      HasGerm {y : Fin 4 → ℝ | Fin.init y ∈ G} (Fin.snoc x 0) C := by
  classical
  obtain ⟨s, h1, h2⟩ := exists_shearedCoords_separates h.1
  have := hne.card_pos
  obtain hc | hc | hc : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    obtain ⟨φ, κ, hch⟩ := exists_isStarChart_half (shearedCoords s x) (h1 a (by simp))
    exact ⟨_, _, Or.inr (Or.inl ⟨rfl, Finset.card_singleton a⟩), modelCone_halfDisc,
      h.hasGerm_of_isStarChart (s := s) (by simpa using hch) hasGerm_sheet_half⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨φ, κ, hch, -⟩ := exists_isStarChart_line (shearedCoords s x) (h1 a (by simp))
      (h1 b (by simp)) (h2 a (by simp) b (by simp) hab)
    exact ⟨_, _, Or.inl rfl, modelCone_disc,
      h.hasGerm_of_isStarChart (s := s) (by simpa [image_pair] using hch) hasGerm_sheet_line⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    obtain ⟨φ, κ, hch⟩ := exists_isStarChart_triple (shearedCoords s x) (h1 a (by simp))
      (h1 b (by simp))
      (h1 c (by simp)) (h2 a (by simp) b (by simp) hab) (h2 a (by simp) c (by simp) hac)
      (h2 b (by simp) c (by simp) hbc)
    exact ⟨_, _, Or.inr (Or.inr rfl), modelCone_tripleLine,
      h.hasGerm_of_isStarChart (s := s) (by simpa [image_insert_eq] using hch)
        hasGerm_sheet_triple⟩

end HandleCalculus.Shadow
