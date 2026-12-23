/-
Examples of families of Riemann surfaces with open and closed boundary.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeExists
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatAnnuli
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.ThinExists
import Canon.Lemmas.StatementNotions.OpenModuli.FlatStrips
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Coefficients
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.HoledDisc
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Pieces
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ThinAnnulus
import Canon.Lemmas.StatementNotions.OpenModuli.Renumber
import Canon.Models.FurtherNotions.HalfDiscClasses
import Canon.Models.FurtherNotions.RoundHoles
import Canon.Models.FurtherNotions.StripFamilies
import Canon.Models.StatementNotions.OpenModuli.ArcSurface
import Canon.Models.StatementNotions.OpenModuli.DiscStructures
import Canon.Models.StatementNotions.OpenModuli.PuncturedDisc
import Canon.Models.StatementNotions.OpenModuli.StripLengths
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Families of Riemann surfaces with open and closed boundary: examples

* Discs with any number of incoming boundaries of both kinds and one outgoing boundary.
* Compact surfaces with intervals in the boundary.
* Annuli and strips: the thin ones, gluing, lengths.
* Isomorphisms.
* Gluing: existence, uniqueness, associativity, units.
* Disjoint unions.
-/

namespace StatementNotions.OpenModuli.OpenClosedFamily

open ChainFactorization Set Topology
open scoped Manifold ContDiff

universe u

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} {n : ℕ}

/-! ### Surfaces -/

/-- Discs with one outgoing open boundary and any number of incoming boundaries, `c` closed and `k`
open, their free boundaries labelled in any way. -/
theorem nonempty_disc (c k : ℕ) (a : Fin (k + 1) → L) (n : ℕ) :
    Nonempty (OpenClosedFamily ⟨c, k, fun i => a i.castSucc, fun i => a i.succ⟩
      (.interval (a 0) (a (Fin.last k))) n) :=
  ⟨PuncturedDisc.family ⟨c, k, fun i => a i.castSucc, fun i => a i.succ⟩ a (fun _ => rfl)
    (fun _ => rfl) n⟩

/-- Intervals in the boundary of a compact Riemann surface, with coordinates about them in which
they are `[-1, 1]`, give a surface with collars: the one without the intervals. -/
theorem exists_of_arcCoordinates {S : DBraneSurface.Ordinary (noThin α β)} (κ : ArcCoordinates S)
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (n : ℕ) :
    ∃ (X : OpenClosedFamily α β n) (j : X.carrier → S.surface.carrier),
      Topology.IsOpenEmbedding j ∧ range j = (⋃ o, range (S.surface.arcParam o))ᶜ ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) j x (X.J b x v) = planeI (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x v)) ∧
      ∀ (x : (𝓡∂ 2).boundary X.carrier) (y : S.surface.freeBoundary), j x = y →
        X.label x = S.label y :=
  ⟨(κ.family hα hβ n).toOpenClosed (α := ⟨α, hα⟩) (β := ⟨β, hβ⟩), Subtype.val,
    κ.body.isOpen.isOpenEmbedding_subtypeVal, Subtype.range_coe,
    fun _ x v => by
      have h := mfderiv_val_timesI κ.body x v
      rw [← planeI_eq_timesI] at h
      exact h,
    fun _ _ h => congrArg S.label (Subtype.ext h)⟩

/-- Without closed boundaries these are the families of surfaces with open boundary. -/
theorem bijective_toOpen (α β : OpenBoundary L) (n : ℕ) :
    Function.Bijective (toOpen : OpenClosedFamily α.1 β.1 n → SurfaceFamily α.1 β.1 n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨SurfaceFamily.toOpenClosed, fun X => ?_,
    fun _ => rfl⟩
  cases X
  simp only [toOpen, SurfaceFamily.toOpenClosed]
  congr 1 <;> funext k
  · rcases k with k | k
    · exact (isEmpty_closed α).elim k
    · rfl
  · rcases k with k | k
    · exact (isEmpty_closed β).elim k
    · rfl

/-- A surface without open and closed boundaries is compact. -/
theorem compactSpace (X : OpenClosedFamily α β n) (hα : α.numClosed = 0 ∧ α.numOpen = 0)
    (hβ : β.numClosed = 0 ∧ β.numOpen = 0) : CompactSpace X.carrier := by
  have : IsEmpty (Fin α.numClosed ⊕ Fin α.numOpen) := by
    rw [hα.1, hα.2]
    infer_instance
  have : IsEmpty (Fin β.numClosed ⊕ Fin β.numOpen) := by
    rw [hβ.1, hβ.2]
    infer_instance
  have h := X.isCompact_core ((ExtendedSimplex.chart n).symm 0)
  rw [iUnion_of_empty, iUnion_of_empty, union_empty, compl_empty] at h
  exact ⟨h⟩

/-- Without incoming closed boundaries every component has a free boundary. -/
theorem nonempty_freeBoundary (X : OpenClosedFamily α β n) (hα : α.numClosed = 0) (x : X.carrier) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary X.carrier).Nonempty :=
  (X.nonempty_boundary ((ExtendedSimplex.chart n).symm 0) x).resolve_right fun ⟨i, _⟩ =>
    (hα ▸ i).elim0

/-- A free boundary has one D-brane. -/
theorem label_eq_of_mem_connectedComponent (X : OpenClosedFamily α β n)
    {x y : (𝓡∂ 2).boundary X.carrier} (h : y ∈ connectedComponent x) : X.label y = X.label x :=
  X.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent h
    mem_connectedComponent

/-- No component is a sphere or a torus: a compact component has a free boundary. -/
theorem nonempty_freeBoundary_of_isCompact (X : OpenClosedFamily α β n) (x : X.carrier)
    (hx : IsCompact (connectedComponent x)) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary X.carrier).Nonempty := by
  have ha : annulus = Complex.exp '' (Complex.re ⁻¹' Ioo 0 (Real.log 8)) := by
    ext z
    refine ⟨fun hz => ⟨Complex.log z, ?_, Complex.exp_log ?_⟩, ?_⟩
    · rw [mem_preimage, Complex.log_re]
      exact ⟨Real.log_pos hz.1, Real.log_lt_log (one_pos.trans hz.1) hz.2⟩
    · exact norm_pos_iff.1 (one_pos.trans hz.1)
    · rintro ⟨w, hw, rfl⟩
      exact one_mul (Complex.exp w) ▸ mem_annulus_of_log norm_one hw
  have : PreconnectedSpace annulus := Subtype.preconnectedSpace
    (ha ▸ ((convex_Ioo 0 _).is_linear_preimage Complex.reLm.isLinear).isPreconnected.image _
      Complex.continuous_exp.continuousOn)
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  refine (X.nonempty_boundary b x).resolve_right fun ⟨i, z, hz⟩ => ?_
  let e := collarAnnulus (o := α.numOpen) i
  have hc : range (X.incoming (.inl i) b) ⊆ connectedComponent x := by
    rw [connectedComponent_eq hz, ← e.symm.surjective.range_comp]
    exact (isPreconnected_range (((X.isCollar_incoming _).1.isOpenEmbedding _).continuous.comp
      e.symm.continuous)).subset_connectedComponent ⟨e z, congrArg _ (e.symm_apply_apply z)⟩
  obtain ⟨s, hs, hs'⟩ := Filter.mem_comap.1 (X.tendsto_incoming (.inl i) b hx.compl_mem_cocompact)
  obtain ⟨r, hr, hr'⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hs (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 8)))
  have hn : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg (one_pos.trans hr'.1).le
  let w : annulus := ⟨r, (show 1 < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ < 8 by rwa [hn])⟩
  refine hs' (a := e.symm w) ?_ (hc (mem_range_self _))
  rwa [mem_preimage, show collarRadius (.inl i : Fin α.numClosed ⊕ Fin α.numOpen) (e.symm w).1 = r
    from (norm_mk_sub _).symm.trans ((congrArg (fun w : annulus => ‖w.1‖)
      (e.apply_symm_apply w)).trans hn)]

/-- Incoming and outgoing boundaries are different ends of the surface. -/
theorem disjoint_ends (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) (i j) :
    Disjoint (((𝓝[>] 1).comap fun z : collar i => collarRadius i z).map (X.incoming i b))
      (((𝓝[<] 8).comap fun z : collar j => collarRadius j z).map (X.outgoing j b)) := by
  refine Filter.disjoint_of_disjoint_of_mem (disjoint_left.2 ?_)
    (Filter.image_mem_map (Filter.preimage_mem_comap (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 4)))))
    (Filter.image_mem_map (Filter.preimage_mem_comap (mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (4 : ℝ) < 8)))))
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
  exact ((X.radius_le_radius i j b z w h.symm).trans_lt hz).not_gt hw

/-- A tangent vector and its image under the complex structure are linearly independent. -/
theorem J_ne_smul (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) (x : X.carrier)
    {v : TangentSpace (𝓡∂ 2) x} (hv : v ≠ 0) (s : ℝ) : X.J b x v ≠ s • v := fun h => by
  have h1 := X.isComplexFamily.1 b x v
  rw [h, map_smul, h, smul_smul, ← sub_eq_zero, sub_neg_eq_add, ← one_smul ℝ v, smul_smul,
    ← add_smul] at h1
  exact hv ((smul_eq_zero.1 h1).resolve_left (by nlinarith [mul_self_nonneg s]))

/-- The complex structures of the members of a family vary continuously with the parameter. -/
theorem continuous_J (X : OpenClosedFamily α β n) (x : X.carrier) (v : TangentSpace (𝓡∂ 2) x) :
    Continuous fun b => X.J b x v := by
  have h := X.isComplexFamily.2.continuous.comp
    (Continuous.prodMk_left (Y := X.carrier) (X := ExtendedSimplex n) x)
  have h' : Continuous fun b => (X.J b x : Plane →L[ℝ] Plane) :=
    (FiberBundle.totalSpaceMk_isInducing (Plane →L[ℝ] Plane)
      (fun x : X.carrier => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) x).continuous_iff.2 h
  have he (w : Plane) : Continuous fun A : Plane →L[ℝ] Plane => A w := continuous_eval_const w
  exact (he v).comp h'

/-! ### Annuli -/

/-- There is an annulus, without free boundary, whose incoming collar is its outgoing collar. -/
theorem exists_annulus (L : Type u) (n : ℕ) :
    ∃ X : OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
      ⟨1, 0, Fin.elim0, Fin.elim0⟩ n,
      X.outgoing = X.incoming ∧ IsEmpty ((𝓡∂ 2).boundary X.carrier) :=
  ⟨ThinAnnulus.family L n, rfl, ThinAnnulus.isEmpty_boundary⟩

/-- If the outgoing collars of a connected surface are its incoming ones and one of them is closed,
it covers the surface, which is a thin annulus. -/
theorem surjective_incoming (X : OpenClosedFamily α α n) [PreconnectedSpace X.carrier]
    (h : X.outgoing = X.incoming) (i : Fin α.numClosed) (b : ExtendedSimplex n) :
    Function.Surjective (X.incoming (.inl i) b) := by
  let k : Fin α.numClosed ⊕ Fin α.numOpen := .inl i
  have hi := (X.isCollar_incoming k).1.isOpenEmbedding b
  have hr : Continuous fun z : collar k => collarRadius k z :=
    (continuous_collarRadius k).comp continuous_subtype_val
  have h1 : IsClosed (X.incoming k b '' {z | collarRadius k z ≤ 3}) :=
    isClosed_image_collar hi.continuous (X.tendsto_incoming k b) (isClosed_le hr continuous_const)
      fun S hS => by
        obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.1 hS
        obtain ⟨s, hs, hsT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
        have hm := (isCompact_collarRadius_mem_Icc k hs
          (by norm_num : (3 : ℝ) < 8)).compl_mem_cocompact
        exact Filter.mem_inf_principal.2 (Filter.mem_of_superset hm fun z hz hz' =>
          hTS (hsT ⟨z.2.1, not_le.1 fun h => hz ⟨h, hz'⟩⟩))
  have h2 : IsClosed (X.incoming k b '' {z | 3 ≤ collarRadius k z}) :=
    isClosed_image_collar hi.continuous (h ▸ X.tendsto_outgoing k b)
      (isClosed_le continuous_const hr) fun S hS => by
        obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.1 hS
        obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
        have hm := (isCompact_collarRadius_mem_Icc k
          (by norm_num : (1 : ℝ) < 3) hs).compl_mem_cocompact
        exact Filter.mem_inf_principal.2 (Filter.mem_of_superset hm fun z hz hz' =>
          hTS (hsT ⟨not_le.1 fun h => hz ⟨hz', h⟩, z.2.2⟩))
  have hu : {z : collar k | collarRadius k z ≤ 3} ∪ {z | 3 ≤ collarRadius k z} = univ :=
    eq_univ_of_forall fun _ => le_total _ (3 : ℝ)
  have hc := h1.union h2
  rw [← image_union, hu, image_univ] at hc
  have : Nonempty (collar k) :=
    ⟨(collarAnnulus (o := α.numOpen) i).symm ⟨2, by norm_num [annulus]⟩⟩
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hc, hi.isOpen_range⟩ (range_nonempty _))

/-- Gluing that annulus to a surface does not change the surface. -/
theorem exists_isComposite_annulus
    (X : OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L) β n) :
    ∃ (A : OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
        ⟨1, 0, Fin.elim0, Fin.elim0⟩ n) (i : ExtendedSimplex n → A.carrier → X.carrier),
      A.outgoing = A.incoming ∧ IsComposite A X X i fun _ x => x := by
  have h0 := X.isCollar_incoming (.inl (0 : Fin 1))
  refine ⟨ThinAnnulus.family L n, X.incoming (.inl (0 : Fin 1)), rfl,
    ⟨⟨h0.1, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x => ThinAnnulus.isEmpty_boundary.elim x⟩,
      fun b x v => h0.2.1 b x v⟩, ⟨(IsIso.refl X).isSmoothEmbedding, fun b x v => ?_⟩,
    fun b z => .inr ⟨z, rfl⟩, fun b x y => ⟨fun h => ⟨.inl (0 : Fin 1), x, rfl, h⟩, ?_⟩, ?_,
    fun k b z => rfl⟩
  · rw [zero_smul, one_smul, zero_add]
    exact h0.2.1 b x v
  · have h : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y : X.carrier => y) x = .id ℝ _ := mfderiv_id
    rw [h]
    rfl
  · rintro ⟨k | k, z, rfl, rfl⟩
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · exact k.elim0
  · rintro (k | k) b z
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · exact k.elim0

open FurtherNotions.OpenClosedModuli in
/-- Two annuli can be glued along a circle.  There is one for each complex number `q` with
`0 < ‖q‖ ≤ 1`, whose incoming collar is the outgoing one shrunk and turned by `q`, and gluing
multiplies these numbers. -/
theorem exists_annuli (L : Type u) (n : ℕ) :
    ∃ A : {q : ℂ // q ≠ 0 ∧ ‖q‖ ≤ 1} → OpenClosedFamily
        (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L) ⟨1, 0, Fin.elim0, Fin.elim0⟩ n,
      (∀ q b (z w : ThinAnnulus.fullAnnulus), (A q).incoming (.inl (0 : Fin 1)) b z =
          (A q).outgoing (.inl (0 : Fin 1)) b w ↔ centred w.1 = q * centred z.1) ∧
        ∀ p q r, r.1 = q.1 * p.1 → ∃ i j, IsComposite (A p) (A q) (A r) i j := by
  let E (q : {q : ℂ // q ≠ 0 ∧ ‖q‖ ≤ 1}) : RoundHoles 1 :=
    { point := 0
      factor := fun _ => q
      factor_ne_zero := fun _ => q.2.1
      norm_add_norm_le := fun _ => by simpa using q.2.2
      le_norm_sub := fun i j h => absurd (Subsingleton.elim i j) h }
  refine ⟨fun q => (E q).family L n, fun q b z w => ?_, fun p q r h => ?_⟩
  · have h : centred ((E q).incoming 0 z).1 = q * centred z.1 := by
      rw [RoundHoles.centred_incoming, RoundHoles.place]
      exact zero_add _
    rw [← h]
    exact ⟨fun h => (congrArg (fun x : (E q).region => centred x.1) h).symm,
      fun h => Subtype.ext (centred_injective h.symm)⟩
  · have h' : E r = (E p).comp (E q) := by
      simp only [E, RoundHoles.comp, RoundHoles.place, RoundHoles.mk.injEq]
      exact ⟨funext fun _ => by simp, funext fun _ => h⟩
    beta_reduce
    rw [h']
    exact ⟨_, _, (E p).isComposite (E q) L n⟩

/-! ### Strips -/

/-- There is a strip whose incoming collar is its outgoing collar. -/
theorem exists_outgoing_eq_incoming (s t : L) (n : ℕ) :
    ∃ X : OpenClosedFamily (.interval s t) (.interval s t) n, X.outgoing = X.incoming :=
  ⟨(strip s t 1 le_rfl n).toOpenClosed (α := ⟨.interval s t, rfl⟩) (β := ⟨.interval s t, rfl⟩), rfl⟩

/-- Such a strip has the same labels at both ends. -/
theorem eq_of_outgoing_eq_incoming {s t s' t' : L}
    (X : OpenClosedFamily (.interval s t) (.interval s' t') n) (h : X.outgoing = X.incoming) :
    s = s' ∧ t = t' := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let k : Fin 0 ⊕ Fin 1 := .inr 0
  have key : ∀ z : halfAnnulus, z.1.1 0 = 0 →
      (if z.1.1 1 < 0 then s else t) = if z.1.1 1 < 0 then s' else t' := fun z hz => by
    have hb : X.incoming k b z ∈ (𝓡∂ 2).boundary X.carrier :=
      ((X.isCollar_incoming k).1.mem_boundary_iff b).2 (HalfDiscs.mem_boundary_iff.2 hz)
    exact (X.label_incoming (0 : Fin 1) b z ⟨_, hb⟩ rfl).symm.trans
      (X.label_outgoing (0 : Fin 1) b z ⟨_, hb⟩ (by rw [h]; rfl))
  have h2 : ∀ u : ℝ, |u| = 2 → 1 < ‖(!₂[0, u] : Plane)‖ ∧ ‖(!₂[0, u] : Plane)‖ < 8 := fun u hu => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, hu]
    norm_num
  have hs := key ⟨⟨!₂[0, -2], by simp⟩, h2 _ (by simp)⟩ (by simp)
  have ht := key ⟨⟨!₂[0, 2], by simp⟩, h2 _ (by simp)⟩ (by simp)
  rw [if_pos (by simp), if_pos (by simp)] at hs
  rw [if_neg (by simp), if_neg (by simp)] at ht
  exact ⟨hs, ht⟩

/-- A family of strips that begins with this one and ends with a longer strip, whose collars do not
agree anywhere. -/
theorem exists_outgoing_eq_incoming_ne (s t : L) :
    ∃ (X : OpenClosedFamily (.interval s t) (.interval s t) 1) (b c : ExtendedSimplex 1),
      (∀ z : halfAnnulus, X.outgoing (.inr (0 : Fin 1)) b z = X.incoming (.inr (0 : Fin 1)) b z) ∧
        ∀ z : halfAnnulus,
          X.outgoing (.inr (0 : Fin 1)) c z ≠ X.incoming (.inr (0 : Fin 1)) c z := by
  obtain ⟨X, hX, -⟩ := SurfaceFamily.exists_flatStrip (α := .interval s t) (β := .interval s t)
    ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl⟩ rfl (n := 1) (q := fun t => t.1 1)
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contMDiff).comp
      contMDiff_simplexVal)
  refine ⟨X.toOpenClosed (α := ⟨.interval s t, rfl⟩) (β := ⟨.interval s t, rfl⟩),
    ⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩, fun z => ?_, fun z h => ?_⟩
  · exact ((hX (0 : Fin 1) (0 : Fin 1) _ z z).2 ⟨rfl, by simp⟩).symm
  · have h' := ((hX (0 : Fin 1) (0 : Fin 1) _ z z).1 h.symm).2
    have h0 : z.1.1 = 0 := by
      have h2 : z.1.1 = (2 : ℝ) • z.1.1 := by simpa [one_add_one_eq_two] using h'
      rwa [two_smul, left_eq_add] at h2
    have := z.2.1
    rw [h0, norm_zero] at this
    linarith

/-- The lengths of strips vary freely: over a simplex there are strips whose lengths are any given
smooth function `1 + q²`.  So the moduli of strips contract to the thinnest one, where the source
has a point. -/
theorem exists_strip_of_length (s t : L) {q : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ X : OpenClosedFamily (.interval s t) (.interval s t) n, ∀ b (z w : halfAnnulus),
      X.incoming (.inr (0 : Fin 1)) b z = X.outgoing (.inr (0 : Fin 1)) b w ↔
        z.1.1 = (1 + q b ^ 2) • w.1.1 := by
  obtain ⟨X, hX, -⟩ := SurfaceFamily.exists_flatStrip (α := .interval s t) (β := .interval s t)
    ⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl⟩ rfl hq
  exact ⟨X.toOpenClosed (α := ⟨.interval s t, rfl⟩) (β := ⟨.interval s t, rfl⟩), fun b z w =>
    (hX (0 : Fin 1) (0 : Fin 1) b z w).trans (and_iff_right rfl)⟩

open FurtherNotions.OpenClosedModuli (collarCentre) in
/-- So do the lengths of annuli, and of several annuli and strips together. -/
theorem exists_annuli_of_length (α : OpenClosedBoundary L) {q : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ X : OpenClosedFamily α α n, ∀ k k' b z w, X.incoming k b z = X.outgoing k' b w ↔
      k = k' ∧ z.1.1 - collarCentre k = (1 + q b ^ 2) • (w.1.1 - collarCentre k') :=
  (FurtherNotions.OpenClosedModuli.exists_flat α hq).imp fun _ h => h.1

section Lengths

variable (s t : L) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (n : ℕ)

/-- The strip `1 < |z| < 8 R` in the half-plane. -/
noncomputable abbrev flatStrip : OpenClosedFamily (.interval s t) (.interval s t) n :=
  (strip s t R hR n).toOpenClosed (α := ⟨.interval s t, rfl⟩) (β := ⟨.interval s t, rfl⟩)

/-- Gluing the strips `1 < |z| < 8 R` and `1 < |z| < 8 R'` gives the strip `1 < |z| < 8 R R'`. -/
theorem exists_isComposite_strip :
    ∃ i j, IsComposite (flatStrip s t hR n) (flatStrip s t hR' n)
      (flatStrip s t (one_le_mul_of_one_le_of_one_le hR hR') n) i j :=
  ⟨_, _, isComposite_toOpen_iff.1 (isComposite_strip hR hR' n)⟩

/-- Strips can be glued. -/
theorem exists_isComposite_interval (s t : L) (n : ℕ) :
    ∃ (X Y Z : OpenClosedFamily (.interval s t) (.interval s t) n)
      (i : ExtendedSimplex n → X.carrier → Z.carrier)
      (j : ExtendedSimplex n → Y.carrier → Z.carrier), IsComposite X Y Z i j :=
  ⟨_, _, _, exists_isComposite_strip s t one_le_two one_le_two n⟩

/-- Strips are isomorphic only if they have the same length. -/
theorem exists_isIso_strip_iff :
    (∃ φ, IsIso (flatStrip s t hR n) (flatStrip s t hR' n) φ) ↔ R = R' :=
  ⟨fun ⟨_, h⟩ => eq_of_isIso_strip (isIso_toOpen_iff.2 h), fun h => by
    subst h
    exact ⟨_, IsIso.refl _⟩⟩

/-- The moduli of strips are connected: strips of every length are joined to the thinnest one by a
family over an interval. -/
theorem exists_family_flatStrip : ∃ X : OpenClosedFamily (.interval s t) (.interval s t) 1,
    (∃ φ, IsIso (X.comap fun _ => 0) (flatStrip s t le_rfl 0) φ) ∧
      ∃ φ, IsIso (X.comap fun _ => 1) (flatStrip s t hR 0) φ :=
  let α : OpenBoundary L := ⟨.interval s t, rfl⟩
  let ⟨X, ⟨φ, h⟩, ψ, h'⟩ := FurtherNotions.OpenModuli.exists_family_strip s t hR
  ⟨X.toOpenClosed (α := α) (β := α), ⟨φ, (isIso_toOpen_iff (α := α) (β := α)).1 h⟩, ψ,
    (isIso_toOpen_iff (α := α) (β := α)).1 h'⟩

end Lengths

/-! ### Isomorphisms -/

/-- Being isomorphic is an equivalence relation. -/
theorem equivalence_isIso (α β : OpenClosedBoundary L) (n : ℕ) :
    Equivalence fun X Y : OpenClosedFamily α β n => ∃ φ, IsIso X Y φ where
  refl X := ⟨_, .refl X⟩
  symm := fun ⟨_, h⟩ => h.exists_symm.imp fun _ h' => h'.1
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩

/-- An isomorphism of families moves continuously with the parameter. -/
theorem continuous_of_isIso {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsIso X Y φ) :
    Continuous fun p : ExtendedSimplex n × X.carrier => φ p.1 p.2 :=
  continuous_snd.comp h.isSmoothEmbedding.1.2.contMDiff.continuous

/-- Isomorphic surfaces are homeomorphic. -/
theorem nonempty_homeomorph_of_isIso {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsIso X Y φ) :
    Nonempty (X.carrier ≃ₜ Y.carrier) :=
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  ⟨(h.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective (h.surjective b)⟩

/-- The free boundaries of isomorphic surfaces have the same D-branes. -/
theorem range_label_eq_of_isIso {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsIso X Y φ) :
    range X.label = range Y.label := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨φ b x, (h.isEmbeddingFamily.mem_boundary_iff b).2 x.2⟩,
      h.isSmoothEmbedding.2.2 b x _ rfl⟩
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨x, rfl⟩ := h.surjective b y
    exact ⟨⟨x, (h.isEmbeddingFamily.mem_boundary_iff b).1 hy⟩,
      (h.isSmoothEmbedding.2.2 b ⟨x, _⟩ _ rfl).symm⟩

/-- Discs without open and closed boundaries are isomorphic, whatever their complex structures are,
if and only if their boundaries have the same D-brane. -/
theorem exists_isIso_disc_iff {J I : Canon.Models.CayleyDisc.Surface → Plane →L[ℝ] Plane}
    (hJ : IsComplexFamily (n := 0) (M := Canon.Models.CayleyDisc.Surface) fun _ => J)
    (hI : IsComplexFamily (n := 0) (M := Canon.Models.CayleyDisc.Surface) fun _ => I)
    (h : ∀ x v, ∃ s t : ℝ, 0 < t ∧ J x v = s • v + t • I x v) (a a' : L) :
    (∃ φ, IsIso (DiscStructures.disc hJ a) (DiscStructures.disc hI a') φ) ↔ a = a' := by
  refine ⟨fun ⟨φ, hφ⟩ => ?_, fun e => e ▸ ⟨_, DiscStructures.isIso_disc hJ hI a h⟩⟩
  have h1 : a ∈ range (DiscStructures.disc hJ a).label :=
    ⟨⟨Canon.Models.CayleyDisc.pole true, (Canon.Models.CayleyDisc.mem_boundary_iff _).2
      (Canon.Models.CayleyDisc.norm_centre true)⟩, rfl⟩
  rw [range_label_eq_of_isIso hφ] at h1
  obtain ⟨_, rfl⟩ := h1
  rfl

/-- Strips have isomorphisms, such as the identity. -/
theorem exists_isIso (s t : L) (n : ℕ) :
    ∃ (X : OpenClosedFamily (.interval s t) (.interval s t) n)
      (φ : ExtendedSimplex n → X.carrier → X.carrier), IsIso X X φ :=
  ⟨flatStrip s t le_rfl n, _, IsIso.refl _⟩

/-- No isomorphism is antiholomorphic at a point. -/
theorem not_isIso_of_antiholomorphic {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (b : ExtendedSimplex n) (x : X.carrier)
    (h : ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) =
      -Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)) : ¬ IsIso X Y φ := fun hφ => by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡∂ 2) x, v ≠ 0 := exists_ne (0 : Plane)
  obtain ⟨s, t, ht, e⟩ := hφ.isSmoothEmbedding.2.1 b x v
  have h0 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v ≠ 0 := fun h0 =>
    hv ((hφ.isEmbeddingFamily.isInvertible_mfderiv b x).injective (h0.trans (map_zero _).symm))
  refine Y.J_ne_smul b _ h0 (-s / (1 + t)) ?_
  have h1 := (h v).symm.trans e
  rw [neg_eq_iff_add_eq_zero, ← add_left_comm] at h1
  have h2 : (1 + t) • Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v) =
      (-s) • mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v := by
    rw [add_smul, one_smul, neg_smul, ← add_eq_zero_iff_eq_neg, ← h1]
    abel
  rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Discs without open and closed boundaries have isomorphisms that are not holomorphic. -/
theorem exists_isIso_not_isHolomorphicAt (a : L) :
    ∃ (X Y : OpenClosedFamily (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary L)
        ⟨0, 0, Fin.elim0, Fin.elim0⟩ 0) (φ : ExtendedSimplex 0 → X.carrier → Y.carrier),
      IsIso X Y φ ∧ ∃ b x, ¬ IsHolomorphicAt X Y φ b x := by
  obtain ⟨J, hJ, hJ', x, v, hv⟩ := DiscStructures.exists_isComplexFamily
  exact ⟨_, _, _, DiscStructures.isIso_disc hJ (isComplexFamily_of_borderedRiemannSurface _ 0) a
    hJ', (ExtendedSimplex.chart 0).symm 0, x, fun h =>
      hv (DiscStructures.eq_of_isHolomorphicAt _ _ _ h v)⟩

/-- Thinnest strips are isomorphic only if they identify the boundaries in the same way. -/
theorem exists_isIso_isStrip_iff {α β : OpenBoundary L} {e e' : BoundaryIso α.1 β.1}
    {X Y : OpenClosedFamily α.1 β.1 n} (hX : IsStrip e X) (hY : IsStrip e' Y) :
    (∃ φ, IsIso X Y φ) ↔ ∀ k, e.intervals k = e'.intervals k := by
  constructor
  · rintro ⟨φ, h⟩ k
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    let z : halfAnnulus := ⟨⟨!₂[2, 0], by simp⟩, by simp [EuclideanSpace.norm_eq], by
      simp [EuclideanSpace.norm_eq]; norm_num⟩
    by_contra hk
    exact Y.outgoing_ne _ _ (Sum.inr_injective.ne hk) b z z
      ((h.outgoing (.inr (e.intervals k)) b z).symm.trans ((congrArg _ (hX.1 k b z)).trans
        ((h.incoming (.inr k) b z).trans (hY.1 k b z).symm)))
  · intro h
    obtain ⟨φ, hφ⟩ := SurfaceFamily.IsStrip.exists_isIso (isStrip_toOpen_iff.2 hX)
      (isStrip_toOpen_iff.2 ⟨fun k b z => (h k ▸ hY.1 k b z :), hY.2⟩)
    exact ⟨φ, isIso_toOpen_iff.1 hφ⟩

/-! ### Gluing -/

/-- The surfaces glued from two given ones are isomorphic. -/
theorem exists_isIso_of_isComposite {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z Z' : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (h : IsComposite X Y Z i j)
    (h' : IsComposite X Y Z' i' j') : ∃ φ, IsIso Z Z' φ :=
  h.exists_isIso h'

/-- Any two composable surfaces can be glued. -/
theorem exists_isComposite (X : OpenClosedFamily α β n) (Y : OpenClosedFamily β γ n) :
    ∃ (Z : OpenClosedFamily α γ n) (i : _) (j : _), IsComposite X Y Z i j :=
  FurtherNotions.OpenClosedModuli.exists_isComposite X Y

/-- Surfaces glued from isomorphic surfaces are isomorphic. -/
theorem exists_isIso_of_isIso {X X' : OpenClosedFamily α β n} {Y Y' : OpenClosedFamily β γ n}
    {Z Z' : OpenClosedFamily α γ n} {φ ψ i j i' j'} (hφ : IsIso X X' φ) (hψ : IsIso Y Y' ψ)
    (h : IsComposite X Y Z i j) (h' : IsComposite X' Y' Z' i' j') : ∃ χ, IsIso Z Z' χ :=
  (FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.exists_isIso_pieces
    h h' hφ hψ).imp fun _ h => h.1

/-- Gluing is associative. -/
theorem isComposite_assoc {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily γ δ n} {V : OpenClosedFamily α γ n} {W : OpenClosedFamily β δ n}
    {T : OpenClosedFamily α δ n} (hV : ∃ i j, IsComposite X Y V i j)
    (hW : ∃ i j, IsComposite Y Z W i j) (hT : ∃ i j, IsComposite V Z T i j) :
    ∃ i j, IsComposite X W T i j :=
  let ⟨_, _, hV⟩ := hV
  let ⟨_, _, hW⟩ := hW
  let ⟨_, _, hT⟩ := hT
  let ⟨_, h, _⟩ := hV.assoc hT hW
  ⟨_, _, h⟩

/-- Gluing the thinnest strips to a surface does not change it. -/
theorem exists_isComposite_isStrip {α β : OpenBoundary L} {S : OpenClosedFamily α.1 α.1 n}
    (hS : IsStrip (.refl α.1) S) (X : OpenClosedFamily α.1 β.1 n) :
    ∃ i, IsComposite S X X i fun _ x => x :=
  let ⟨i, h⟩ := SurfaceFamily.exists_isComposite_refl_left (isStrip_toOpen_iff.2 hS) X.toOpen
  ⟨i, isComposite_toOpen_iff.1 h⟩

open FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily in
/-- Gluing has units: thin annuli and strips, whose incoming collars are the outgoing ones. -/
theorem exists_unit (α : OpenClosedBoundary L) (n : ℕ) : ∃ U : OpenClosedFamily α α n,
    U.outgoing = U.incoming ∧
      (∀ (β) (X : OpenClosedFamily α β n), ∃ i, IsComposite U X X i fun _ x => x) ∧
        ∀ (β) (X : OpenClosedFamily β α n), ∃ j, IsComposite X U X (fun _ x => x) j := by
  obtain ⟨U, hU⟩ := exists_isThin_refl α n
  refine ⟨U, funext fun k => funext fun b => funext fun z => ?_,
    fun β X => exists_isComposite_refl_left hU X, fun β X => exists_isComposite_refl_right hU X⟩
  have h := hU.outgoing b ⟨k, z⟩
  rwa [FurtherNotions.OpenClosedModuli.EndPoint.map_refl] at h

section HalfDiscs

open FurtherNotions.HalfDiscClasses

variable {k : ℕ} (a : Fin (k + 1) → L) (D D' : HalfDiscs k) (n : ℕ)

/-- A half-disc out of which smaller ones are taken, its free boundary labelled from left to
right. -/
noncomputable abbrev halfDisc : OpenClosedFamily ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩
    (.interval (a 0) (a (Fin.last k))) n :=
  let α : OpenClosedBoundary L := ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩
  (D.family (α := α) rfl a (fun _ => rfl) (fun _ => rfl) n).toOpenClosed (α := ⟨α, rfl⟩)
    (β := ⟨.interval (a 0) (a (Fin.last k)), rfl⟩)

/-- Half-discs out of which smaller ones are taken have moduli: they are isomorphic if and only if
they are similar. -/
theorem exists_isIso_halfDisc_iff : (∃ φ, IsIso (halfDisc a D n) (halfDisc a D' n) φ) ↔
    ∃ (r : ℝ) (hr : 0 < r), D' = dilate D hr :=
  let α : OpenClosedBoundary L := ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩
  have h : (∃ φ, IsIso (halfDisc a D n) (halfDisc a D' n) φ) ↔
      ∃ φ, SurfaceFamily.IsIso (D.family (α := α) rfl a (fun _ => rfl) (fun _ => rfl) n)
        (D'.family (α := α) rfl a (fun _ => rfl) (fun _ => rfl) n) φ :=
    exists_congr fun _ => isIso_toOpen_iff.symm
  h.trans exists_isIso_iff

variable {a D n}

/-- A strip of positive length changes them. So it is not a unit for gluing, and the moduli of
strips cannot be replaced by a point without changes to those of other surfaces. -/
theorem not_exists_isIso_of_isComposite_strip {R : ℝ} (hR : 1 < R) (i₀ : Fin k) {Z i j}
    (h : IsComposite (halfDisc a D n) (flatStrip _ _ hR.le n) Z i j) :
    ¬ ∃ φ, IsIso (halfDisc a D n) Z φ := fun ⟨_, hφ⟩ => by
  have h' : IsComposite (halfDisc a D n) (flatStrip _ _ hR.le n) (halfDisc a (D.enlarge hR.le) n)
      (fun _ => D.inner hR.le) fun _ => D.outerPart hR.le :=
    isComposite_toOpen_iff.1 (D.isComposite_strip hR.le
      (α := ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩) rfl a (fun _ => rfl) (fun _ => rfl) n)
  obtain ⟨_, hψ⟩ := h.exists_isIso h'
  obtain ⟨r, hr, h⟩ := (exists_isIso_halfDisc_iff ..).1 ⟨_, hφ.trans hψ⟩
  exact enlarge_ne_dilate D hr hR i₀ h

end HalfDiscs

/-- Surfaces that are glued along no boundaries remain apart. -/
theorem not_preconnectedSpace_of_isComposite {X : OpenClosedFamily α β n}
    {Y : OpenClosedFamily β γ n} {Z : OpenClosedFamily α γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsComposite X Y Z i j) [IsEmpty (Fin β.numClosed ⊕ Fin β.numOpen)] [Nonempty X.carrier]
    [Nonempty Y.carrier] : ¬ PreconnectedSpace Z.carrier := fun _ => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hu : range (i b) ∪ range (j b) = univ := eq_univ_of_forall (h.mem_range b)
  obtain ⟨z, -, ⟨x, hx⟩, y, hy⟩ := isPreconnected_univ (range (i b)) (range (j b))
    (h.left.1.1.isOpenEmbedding b).isOpen_range (h.right.1.1.isOpenEmbedding b).isOpen_range hu.ge
    ⟨_, mem_univ _, mem_range_self (Classical.arbitrary X.carrier)⟩
    ⟨_, mem_univ _, mem_range_self (Classical.arbitrary Y.carrier)⟩
  exact isEmptyElim ((h.eq_iff b x y).1 (hx.trans hy.symm)).choose

/-! ### Disjoint unions -/

section Unions

variable {α' β' : OpenClosedBoundary L}

/-- Any two surfaces have a disjoint union, which is unique up to isomorphism. -/
theorem exists_isUnion_unique (X : OpenClosedFamily α α' n) (Y : OpenClosedFamily β β' n) :
    ∃ Z : OpenClosedFamily (α.union β) (α'.union β') n, (∃ i j, IsUnion X Y Z i j) ∧
      ∀ Z', (∃ i j, IsUnion X Y Z' i j) → ∃ φ, IsIso Z Z' φ :=
  let ⟨Z, i, j, h⟩ := exists_isUnion X Y
  ⟨Z, ⟨i, j, h⟩, fun _ ⟨_, _, h'⟩ => h.exists_isIso h'⟩

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- A disjoint union of two surfaces is not connected. -/
theorem not_preconnectedSpace_of_isUnion (h : IsUnion X Y Z i j) [Nonempty X.carrier]
    [Nonempty Y.carrier] : ¬ PreconnectedSpace Z.carrier := fun _ => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hu : range (i b) ∪ range (j b) = univ := eq_univ_of_forall (h.mem_range b)
  obtain ⟨z, -, ⟨x, hx⟩, y, hy⟩ := isPreconnected_univ (range (i b)) (range (j b))
    (h.left.1.1.isOpenEmbedding b).isOpen_range (h.right.1.1.isOpenEmbedding b).isOpen_range hu.ge
    ⟨_, mem_univ _, mem_range_self (Classical.arbitrary X.carrier)⟩
    ⟨_, mem_univ _, mem_range_self (Classical.arbitrary Y.carrier)⟩
  exact h.ne b x y (hx.trans hy.symm)

end Unions

/-- The moduli of the cylinder without open and closed boundaries are a point. -/
theorem isExceptional_cylinder (x : Circle × unitInterval) : IsExceptional x := by
  have hn : ∀ p : Circle × unitInterval, ‖((1 + p.2 : ℝ) : ℂ) * p.1‖ = 1 + p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (by linarith [p.2.2.1])]
  let f : Circle × unitInterval → {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun p =>
    ⟨((1 + p.2 : ℝ) : ℂ) * p.1, by
      rw [hn]
      constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun z => ?_⟩
    · have h' : ((1 + p.2 : ℝ) : ℂ) * p.1 = ((1 + q.2 : ℝ) : ℂ) * q.1 := congrArg Subtype.val h
      have h2 : (p.2 : ℝ) = q.2 := by
        have h3 := congrArg norm h'
        rw [hn, hn] at h3
        linarith
      rw [h2] at h'
      have h4 : ((1 + q.2 : ℝ) : ℂ) ≠ 0 := by
        have := q.2.2.1
        exact_mod_cast (by linarith : (1 + q.2 : ℝ) ≠ 0)
      exact Prod.ext (Circle.ext (mul_left_cancel₀ h4 h')) (Subtype.ext h2)
    · have hz : (z.1 : ℂ) ≠ 0 := fun h => by
        have := z.2.1
        rw [h, norm_zero] at this
        linarith
      have hz' : (‖z.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      refine ⟨(⟨z.1 / ‖z.1‖, ?_⟩, ⟨‖z.1‖ - 1, by linarith [z.2.1], by linarith [z.2.2]⟩),
        Subtype.ext ?_⟩
      · simp [Submonoid.unitSphere, hz]
      · show ((1 + (‖z.1‖ - 1) : ℝ) : ℂ) * (z.1 / ‖z.1‖) = z.1
        rw [add_sub_cancel, mul_div_cancel₀ _ hz']
  have hc : Continuous f := by fun_prop
  have e := (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf))
  refine .inr ⟨(Homeomorph.setCongr ?_).trans ((Homeomorph.Set.univ _).trans e)⟩
  exact PreconnectedSpace.connectedComponent_eq_univ x

/-- The moduli of a closed disc with two holes are no point, although it is compact. -/
theorem not_isExceptional_of_two_holes
    (x : {z : ℂ // ‖z‖ ≤ 4 ∧ 1 ≤ ‖z - 2‖ ∧ 1 ≤ ‖z + 2‖}) : ¬ IsExceptional x :=
  not_isExceptional_holedDisc x

end StatementNotions.OpenModuli.OpenClosedFamily
