/-
Classes on the links of the vertices of a flat polyhedron in a derived subdivision.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.ConeExtension
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SphereClasses
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.CentreVertices
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Edge

/-!
# Classes on links

The link of a centre of a vertex of a flat polyhedron is a 3-sphere and carries no class of degree
two; the part of the link of the centre of an edge beyond it is a 2-sphere, whose classes are
detected by their sum over the simplices through the edge.

## Main results

* `ShadowSignature.exists_primitive_vertexLink`, `ShadowSignature.exists_primitive_edgeLink`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain
open StandardSimplex (verts affineIndependent_verts)

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {X : Set E}

omit [DecidableEq E] in
/-- A complex with the space of a sphere is one with the space of the proper faces of a simplex. -/
theorem exists_maps_properFaces [FiniteDimensional ℝ E] {L : SimplicialComplex ℝ E}
    (hL : L.faces.Finite) {n : ℕ} {q : E → Fin (n + 1) → ℝ}
    (hq : IsPiecewiseAffineBijOn q L.space (Metric.sphere 0 1)) :
    ∃ (h : E → Fin (n + 2) → ℝ) (h' : (Fin (n + 2) → ℝ) → E),
      let M := properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))
      ContinuousOn h L.space ∧ ContinuousOn h' M.space ∧ MapsTo h L.space M.space ∧
        MapsTo h' M.space L.space ∧ LeftInvOn h' h L.space ∧ LeftInvOn h h' M.space := by
  classical
  obtain ⟨p, hp⟩ := exists_bijOn_sphereModel n
  set M := properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))
  have hM : IsCompact M.space := isCompact_space_of_finite_faces finite_properFaceComplex
  have hb := hp.bijOn
  have : Nonempty (Fin (n + 2) → ℝ) := ⟨0⟩
  have : Nonempty E := ⟨0⟩
  have hpc : ContinuousOn (Function.invFunOn p M.space) (Metric.sphere 0 1) :=
    hb.image_eq ▸ continuousOn_of_leftInvOn hM hp.isPiecewiseAffineOn.1 hb.injOn.leftInvOn_invFunOn
  set h := Function.invFunOn p M.space ∘ q
  have hh : BijOn h L.space M.space :=
    (hb.invOn_invFunOn.symm.bijOn hb.surjOn.mapsTo_invFunOn hb.mapsTo).comp hq.bijOn
  have hc : ContinuousOn h L.space := hpc.comp hq.isPiecewiseAffineOn.1 hq.bijOn.mapsTo
  refine ⟨h, Function.invFunOn h L.space, hc, ?_, hh.mapsTo, hh.surjOn.mapsTo_invFunOn,
    hh.injOn.leftInvOn_invFunOn, hh.surjOn.rightInvOn_invFunOn⟩
  exact hh.image_eq ▸ continuousOn_of_leftInvOn (isCompact_space_of_finite_faces hL) hc
    hh.injOn.leftInvOn_invFunOn

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A listing with a point in front lists the rest with it. -/
theorem image_cons {n : ℕ} (a : E) (u : Fin n → E) :
    Finset.univ.image (Fin.cons a u : Fin (n + 1) → E) = insert a (Finset.univ.image u) := by
  ext z; simp [Fin.exists_fin_succ, eq_comm]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The points in front and behind. -/
theorem cons_mem_image {n : ℕ} (a : E) (u : Fin n → E) :
    a ∈ Finset.univ.image (Fin.cons a u : Fin (n + 1) → E) ∧
      ∀ i, u i ∈ Finset.univ.image (Fin.cons a u : Fin (n + 1) → E) := by
  rw [image_cons]
  exact ⟨Finset.mem_insert_self _ _,
    fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ i))⟩

variable (hc : IsCentreMap K c) [FiniteDimensional ℝ E] (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
  (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X) (hK : K.faces.Finite)
include hc hdim hX hfull hK

/-- **No classes on the link of a vertex.** -/
theorem exists_primitive_vertexLink {a : E} (ha : a ∈ centresIn K c X)
    (h0 : centreColour K c a = 0) {ψ : (Fin 3 → E) → ℝ} (hψ : IsAlternating ψ)
    (hclosed : ∀ u : Fin 4 → E, IsLinkListing (derived K c hc)
      {x | x ∈ centresIn K c X → 1 ≤ centreColour K c x} a u → coboundary E 2 ψ u = 0) :
    ∃ g : (Fin 2 → E) → ℝ, IsAlternating g ∧ ∀ h, IsLinkListing (derived K c hc)
      {x | x ∈ centresIn K c X → 1 ≤ centreColour K c x} a h → coboundary E 1 g h = ψ h := by
  classical
  set D := derived K c hc
  set R := restrict D X
  have hDfin : D.faces.Finite := finite_derived hK
  have hDsp : D.space = K.space := (isSubdivision_derived hc).space_eq
  obtain ⟨r, hr, hra⟩ := ha
  have hr1 : r.card = 1 := by
    have h := congrArg Fin.val (hra ▸ h0)
    rw [centreColour_apply hc hr.1] at h
    have := (K.nonempty_of_mem_faces hr.1).card_pos
    simp at h
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hr1
  obtain rfl : v = a := (hc.apply_singleton hr.1).symm.trans hra
  have hvR : {v} ∈ R.faces := by
    refine ⟨mem_derived.2 ⟨{{v}}, ⟨?_, ?_⟩, Finset.singleton_nonempty _, ?_⟩, hr.2⟩
    · simp only [Finset.mem_singleton, forall_eq]; exact hr.1
    · simp
    · rw [Finset.image_singleton, hc.apply_singleton hr.1]
  obtain ⟨-, -, q, hq, -⟩ := exists_linkPair_flat hX (hr.2 (by simp)) hDfin (M := R)
    (fun _ h => h.1) hvR (.of_forall fun _ => by rw [hDsp]) (.of_forall fun _ => by
      rw [space_restrict, fullSet_derived hc hfull])
  set L := D.link {v}
  have hL : L.faces.Finite := hDfin.subset fun _ h => h.1
  obtain ⟨h, h', hhc, hhc', hm, hm', hi, hi'⟩ := exists_maps_properFaces hL hq
  have hmem : ∀ {n : ℕ} {u : Fin (n + 1) → E}, IsLinkListing D
      {x | x ∈ centresIn K c X → 1 ≤ centreColour K c x} v u ↔ L.IsOrderedFace u := by
    intro n u
    constructor
    · rintro ⟨hu, -⟩
      obtain ⟨hnot, hinj⟩ := Fin.cons_injective_iff.1 hu.1
      exact ⟨hinj, (isOrderedFace_comp hu (Fin.succ_injective _)).2,
        Finset.disjoint_singleton_left.2 (by simpa using hnot),
        by rw [← Finset.insert_eq, ← image_cons]; exact hu.2⟩
    · rintro ⟨hinj, -, hdis, hins⟩
      rw [Finset.disjoint_singleton_left] at hdis
      have hu : D.IsOrderedFace (Fin.cons v u : Fin (n + 2) → E) :=
        ⟨Fin.cons_injective_iff.2 ⟨by simpa using hdis, hinj⟩,
          by rw [image_cons, Finset.insert_eq]; exact hins⟩
      refine ⟨hu, fun i _ => Fin.one_le_of_ne_zero fun e => ?_⟩
      exact hdis (injOn_centreColour hdim hu.2 (Finset.mem_coe.2 ((cons_mem_image v u).2 i))
        (Finset.mem_coe.2 (cons_mem_image v u).1) (e.trans h0.symm) ▸
          Finset.mem_image_of_mem u (Finset.mem_univ i))
  let ψ' : (Fin 3 → E) → ℝ := fun u => if L.IsOrderedFace u then ψ u else 0
  have hψ' : ψ' ∈ cocycles L ⊥ 2 := by
    refine ⟨⟨hψ.indicator isOrderedFace_comp_perm, fun u hu => if_neg hu, fun _ hu => hu.2.elim⟩,
      fun u hu => ?_⟩
    rw [coboundary_apply, ← hclosed u (hmem.2 hu), coboundary_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [ψ', if_pos (isOrderedFace_comp hu Fin.succAbove_right_injective)]
  obtain ⟨g, hg, he⟩ := mem_coboundaries_of_three_sphere (fun _ => Iff.rfl) hL
    (card_verts _) hhc hhc' hm hm' hi hi' hψ'
  exact ⟨g, hg.1, fun u hu => (he u (hmem.1 hu)).symm.trans (if_pos (hmem.1 hu))⟩

/-- **Classes beyond an edge are detected by their sums.** -/
theorem exists_primitive_edgeLink (hKm : K.IsCombinatorialManifoldWithBoundary 4)
    (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (ω : (derived K c hc).Orientation 4)
    (hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X)
    {hD : (derived K c hc).faces.Finite} {e : E} (he : e ∈ centresIn K c X)
    (h1 : centreColour K c e = 1) :
    ∃ p, ∀ ψ : (Fin 3 → E) → ℝ, IsAlternating ψ →
      (∀ u : Fin 4 → E, IsLinkListing (derived K c hc)
        {x | x ∈ centresIn K c X → centreColour K c x = 2} e u → coboundary E 2 ψ u = 0) →
      ∑ v ∈ listings 4 hD with centreColour K c ∘ v = id ∧ v 0 = p ∧ v 1 = e,
        (ω.toFun v : ℝ) * ψ ![v 2, v 3, v 4] = 0 →
      ∃ g : (Fin 2 → E) → ℝ, IsAlternating g ∧ ∀ h, IsLinkListing (derived K c hc)
        {x | x ∈ centresIn K c X → centreColour K c x = 2} e h → coboundary E 1 g h = ψ h := by
  classical
  obtain ⟨r, hr, rfl⟩ := he
  have hr2 : r.card = 2 := by
    have h := congrArg Fin.val h1
    rw [centreColour_apply hc hr.1] at h
    simp at h
    omega
  obtain ⟨p₀, q₀, hpq, rfl⟩ := Finset.card_eq_two.1 hr2
  set M := restrict K X
  have hcM : IsCentreMap M c := isCentreMap_restrict hc
  obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_edge hX (hr.2 (by simp : p₀ ∈ ({p₀, q₀} : Finset E))) hK
    (M := M) (fun _ h => h.1) hpq.symm hr hc hcM (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => by rw [space_restrict, hfull])
  set L := upperLink K c hc {p₀, q₀}
  have hL : L.faces.Finite := (finite_derived hK).subset fun _ h => h.1
  obtain ⟨h, h', hhc, hhc', hm, hm', hi, hi'⟩ := exists_maps_properFaces hL hq
  have heA : c {p₀, q₀} ∈ centresIn K c X := ⟨_, hr, rfl⟩
  have hpf : ({p₀} : Finset E) ∈ K.faces :=
    K.down_closed hr.1 (by simp) (Finset.singleton_nonempty _)
  -- the link beyond the edge
  have hmem : ∀ {n : ℕ} {u : Fin (n + 1) → E}, IsLinkListing (derived K c hc)
      {x | x ∈ centresIn K c X → centreColour K c x = 2} (c {p₀, q₀}) u ↔ L.IsOrderedFace u := by
    intro n u
    constructor
    · rintro ⟨hu, hV⟩
      obtain ⟨hnot, hinj⟩ := Fin.cons_injective_iff.1 hu.1
      obtain ⟨C, hC, -, hCu⟩ := mem_derived.1 hu.2
      obtain ⟨t, htC, hte⟩ := Finset.mem_image.1 (hCu.symm ▸ (cons_mem_image _ u).1)
      obtain rfl := hc.injOn (hC.1 t htC) hr.1 hte
      refine ⟨hinj, (isOrderedFace_comp hu (Fin.succ_injective _)).2, fun z hz => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨s, hsC, hsz⟩ := Finset.mem_image.1 (hCu.symm ▸ (cons_mem_image _ u).2 i)
      refine ⟨s, hC.1 s hsC, ?_, hsz⟩
      have hne : s ≠ {p₀, q₀} := fun h => hnot ⟨i, h ▸ hsz.symm⟩
      rcases hC.2 s hsC _ htC with hs | hs
      · exfalso
        have hsX : ↑s ⊆ X := (Finset.coe_subset.2 hs).trans hr.2
        have hcol := hV i (hsz ▸ ⟨s, ⟨hC.1 s hsC, hsX⟩, rfl⟩)
        have hlt := Finset.card_lt_card (hs.ssubset_of_ne hne)
        have h := congrArg Fin.val hcol
        rw [← hsz, centreColour_apply hc (hC.1 s hsC)] at h
        have := (K.nonempty_of_mem_faces (hC.1 s hsC)).card_pos
        simp at h
        omega
      · exact hs.ssubset_of_ne hne.symm
    · rintro ⟨hinj, hf⟩
      obtain ⟨C, hC, -, hall, hCu⟩ := mem_upperLink.1 hf
      have hpre : ∀ i, ∃ s ∈ C, c s = u i := fun i => Finset.mem_image.1
        (hCu.symm ▸ Finset.mem_image_of_mem u (Finset.mem_univ i) : u i ∈ C.image c)
      refine ⟨⟨Fin.cons_injective_iff.2 ⟨?_, hinj⟩, ?_⟩, fun i hA => ?_⟩
      · rintro ⟨i, hi⟩
        obtain ⟨s, hs, hsu⟩ := hpre i
        exact (hall s hs).ne (hc.injOn hr.1 (hC.1 s hs) (hi.symm.trans hsu.symm))
      · rw [image_cons, ← hCu]
        refine mem_derived.2 ⟨insert {p₀, q₀} C, ⟨?_, ?_⟩, Finset.insert_nonempty _ _,
          Finset.image_insert _ _ _⟩
        · simp only [Finset.mem_insert, forall_eq_or_imp]; exact ⟨hr.1, hC.1⟩
        · simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨⟨.inl le_rfl, fun s hs => .inl (hall s hs).subset⟩,
            fun s hs => ⟨.inr (hall s hs).subset, hC.2 s hs⟩⟩
      · obtain ⟨s, hs, hsu⟩ := hpre i
        rw [← hsu, centre_mem_centresIn hc (hC.1 s hs)] at hA
        refine Fin.ext ?_
        rw [← hsu, centreColour_apply hc (hC.1 s hs)]
        have := h3 s ⟨hC.1 s hs, hA⟩
        have := Finset.card_lt_card (hall s hs)
        show min 4 (s.card - 1) = 2
        omega
  have hthree : ∀ v : Fin 5 → E, (derived K c hc).IsOrderedFace v → centreColour K c ∘ v = id → v 1 = c {p₀, q₀} →
      L.IsOrderedFace ![v 2, v 3, v 4] := fun v hv hcv hv1 => by
    have hcol : ∀ i, centreColour K c (v i) = i := fun i => congrFun hcv i
    refine hmem.1 ⟨?_, fun i hA => ?_⟩
    · rw [← hv1]
      convert isOrderedFace_comp hv (e := Fin.succ) (Fin.succ_injective 4) using 1
      funext k; fin_cases k <;> rfl
    · have := Fin.le_def.1 (centreColour_le_two hc h3 hA)
      refine Fin.ext ?_
      fin_cases i <;> simp at this hcol ⊢ <;> simp [hcol] at this ⊢
  refine ⟨p₀, fun ψ hψ hclosed hsum => ?_⟩
  let Λ : ((Fin 3 → E) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∑ v ∈ listings 4 hD with centreColour K c ∘ v = id ∧ v 0 = p₀ ∧ v 1 = c {p₀, q₀},
        (ω.toFun v : ℝ) * φ ![v 2, v 3, v 4]
      map_add' := fun φ φ' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a φ => by simp [Finset.mul_sum, mul_left_comm] }
  have hkill : ∀ d ∈ cocycles L ⊥ 2, d ∈ coboundaries L ⊥ 1 → Λ d = 0 := by
    rintro d - ⟨γ, hγ, hd⟩
    have hom := fun j : Fin 5 => sum_omit_of_colour (hK := hD)
      (fun v hv => injective_col_comp (fun s hs => injOn_centreColour hdim hs) hv) ω 1 j
      (fun g => if g 0 = p₀ ∧ g 1 = c {p₀, q₀} then γ ![g 2, g 3] else 0)
      (fun g hg => if_neg fun h => hbdry _ hg.2 _
        (Finset.mem_image_of_mem g (Finset.mem_univ 1)) (h.2 ▸ heA))
    have h2 := hom 2
    have h3' := hom 3
    have h4 := hom 4
    simp only [Function.comp_apply, show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide,
      show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide,
      show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide, Matrix.cons_val, mul_ite, mul_zero,
      ] at h2 h3' h4
    have hsplit : ∀ f : (Fin 5 → E) → ℝ, ∑ v ∈ listings 4 hD with centreColour K c ∘ v = id ∧
        v 0 = p₀ ∧ v 1 = c {p₀, q₀}, f v = ∑ v ∈ listings 4 hD with
          centreColour K c ∘ v = ⇑(1 : Equiv.Perm (Fin 5)),
            if v 0 = p₀ ∧ v 1 = c {p₀, q₀} then f v else 0 := fun f => by
      rw [← Finset.sum_filter, Finset.filter_filter]
      exact Finset.sum_congr (Finset.filter_congr fun v _ => by rw [Equiv.Perm.coe_one]) fun _ _ => rfl
    show ∑ v ∈ _, _ = (0 : ℝ)
    rw [Finset.sum_congr rfl (g := fun v => (ω.toFun v : ℝ) * γ ![v 3, v 4] -
      (ω.toFun v : ℝ) * γ ![v 2, v 4] + (ω.toFun v : ℝ) * γ ![v 2, v 3]) fun v hv => ?_,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hsplit, hsplit, hsplit, h2, h3', h4]
    · norm_num
    · simp only [Finset.mem_filter, mem_listings] at hv
      rw [hd _ (hthree v hv.1 hv.2.1 hv.2.2.2), coboundary_apply, Fin.sum_univ_three,
        show ![v 2, v 3, v 4] ∘ (0 : Fin 3).succAbove = ![v 3, v 4] by
          funext k; fin_cases k <;> rfl,
        show ![v 2, v 3, v 4] ∘ (1 : Fin 3).succAbove = ![v 2, v 4] by
          funext k; fin_cases k <;> rfl,
        show ![v 2, v 3, v 4] ∘ (2 : Fin 3).succAbove = ![v 2, v 3] by
          funext k; fin_cases k <;> rfl]
      norm_num
      ring
  -- a simplex through the edge
  obtain ⟨t, ht, hrt, htc⟩ := exists_topFace (m := 3) hKm hr.1
  obtain ⟨l, hl, hlt⟩ := Shadow.exists_listing
    (show (t \ {p₀, q₀}).card = 3 by rw [Finset.card_sdiff_of_subset hrt]; omega)
  have hlm : ∀ i, l i ∈ t ∧ l i ≠ p₀ ∧ l i ≠ q₀ := fun i => by
    have h : l i ∈ t \ {p₀, q₀} := hlt ▸ Finset.mem_image_of_mem l (Finset.mem_univ i)
    simpa using h
  let x : Fin 5 → E := ![p₀, q₀, l 0, l 1, l 2]
  have hxi : Function.Injective x := fun i j h => by
    have e₀ : ∀ i, l i ≠ p₀ ∧ p₀ ≠ l i := fun i => ⟨(hlm i).2.1, Ne.symm (hlm i).2.1⟩
    have e₁ : ∀ i, l i ≠ q₀ ∧ q₀ ≠ l i := fun i => ⟨(hlm i).2.2, Ne.symm (hlm i).2.2⟩
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp [x, hl.eq_iff, hpq, hpq.symm, e₀, e₁] at h)
  have hxim : Finset.univ.image x = t := Finset.eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    fin_cases i <;> simp [x, (hlm _).1, hrt (Finset.mem_insert_self p₀ {q₀}),
      hrt (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀))])
    (by rw [Finset.card_image_of_injective _ hxi, htc, Finset.card_univ, Fintype.card_fin])
  have hx : K.IsOrderedFace x := ⟨hxi, hxim.symm ▸ ht⟩
  set v₀ := flag c x
  have hv₀ : (derived K c hc).IsOrderedFace v₀ := isOrderedFace_flag hx
  have hv₀c : centreColour K c ∘ v₀ = id := funext (centreColour_flag hc hx)
  have hv₀0 : v₀ 0 = p₀ := by
    show c _ = p₀
    rw [show (Finset.Iic (0 : Fin 5)).image x = {p₀} by
      rw [show Finset.Iic (0 : Fin 5) = {0} by decide]; rfl]
    exact hc.apply_singleton hpf
  have hv₀1 : v₀ 1 = c {p₀, q₀} := by
    show c _ = _
    rw [show (Finset.Iic (1 : Fin 5)).image x = {p₀, q₀} by
      rw [show Finset.Iic (1 : Fin 5) = {0, 1} by decide, Finset.image_insert,
        Finset.image_singleton]; rfl]
  set w₀ : Fin 3 → E := ![v₀ 2, v₀ 3, v₀ 4]
  have hw₀ : L.IsOrderedFace w₀ := hthree v₀ hv₀ hv₀c hv₀1
  set ψ₀ : (Fin 3 → E) → ℝ := alternation fun y => if y = w₀ then 6 else 0
  have hψ₀c : ψ₀ ∈ cocycles L ⊥ 2 := by
    refine ⟨⟨isAlternating_alternation _, fun y hy => mul_eq_zero_of_right _ (Finset.sum_eq_zero
      fun π _ => mul_eq_zero_of_right _ (if_neg fun (h : y ∘ ⇑π = w₀) =>
        hy ((isOrderedFace_comp_perm y π).1 (h ▸ hw₀)))), fun _ hy => hy.2.elim⟩, fun u hu => ?_⟩
    exfalso
    -- at most three colours lie beyond the edge
    obtain ⟨C, hC, -, hall, hCu⟩ := mem_upperLink.1 hu.2
    have hge : ∀ i, 2 ≤ (centreColour K c (u i) : ℕ) := fun i => by
      obtain ⟨s, hs, hsu⟩ := Finset.mem_image.1
        (hCu.symm ▸ Finset.mem_image_of_mem u (Finset.mem_univ i) : u i ∈ C.image c)
      rw [← hsu, centreColour_apply hc (hC.1 s hs)]
      have := Finset.card_lt_card (hall s hs)
      omega
    have hinj : Function.Injective fun i => (⟨(centreColour K c (u i) : ℕ) - 2, by omega⟩ : Fin 3) :=
      fun i j h => hu.1 (injOn_centreColour hdim hu.2.1 (by simp) (by simp) (Fin.ext (by
        have h' : (centreColour K c (u i) : ℕ) - 2 = (centreColour K c (u j) : ℕ) - 2 :=
          congrArg Fin.val h
        have := hge i
        have := hge j
        omega)))
    simpa using Fintype.card_le_of_injective _ hinj
  have hne : Λ ψ₀ ≠ 0 := by
    show ∑ v ∈ _, _ ≠ (0 : ℝ)
    have hval : ∀ y : Fin 3 → E, (∀ i : Fin 3, (centreColour K c (y i) : ℕ) = i + 2) →
        ψ₀ y = if y = w₀ then 1 else 0 := fun y hy => by
      have hone : ∀ π : Equiv.Perm (Fin 3), y ∘ π = w₀ → π = 1 := fun π h => Equiv.ext fun i => by
        have h2 : ∀ i : Fin 3, (centreColour K c (w₀ i) : ℕ) = i + 2 := fun i => by
          fin_cases i <;> simp [w₀, show ∀ k, centreColour K c (v₀ k) = k from fun k => congrFun hv₀c k]
        have := (hy (π i)).symm.trans ((congrArg (fun z => (centreColour K c z : ℕ)) (congrFun h i)).trans (h2 i))
        exact Fin.ext (by simpa using this)
      simp only [ψ₀, alternation]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))
        (fun π _ hπ => by rw [if_neg fun h => hπ (hone π h), mul_zero]) (by simp)]
      split_ifs with h <;> simp_all [Nat.factorial]
    rw [Finset.sum_eq_single v₀]
    · rw [hval w₀ fun i => by
        fin_cases i <;> simp [w₀, show ∀ k, centreColour K c (v₀ k) = k from fun k => congrFun hv₀c k],
        if_pos rfl, mul_one]
      rcases ω.toFun_eq_one_or _ hv₀ with h | h <;> simp [h]
    · intro v hv hvv
      simp only [Finset.mem_filter, mem_listings] at hv
      rw [hval _ fun i => by
        fin_cases i <;> simp [show ∀ k, centreColour K c (v k) = k from fun k => congrFun hv.2.1 k],
        if_neg, mul_zero]
      intro h
      refine hvv (funext fun i => ?_)
      fin_cases i
      · exact hv.2.2.1.trans hv₀0.symm
      · exact hv.2.2.2.trans hv₀1.symm
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    · exact fun h => absurd (Finset.mem_filter.2
        ⟨mem_listings.2 hv₀, hv₀c, hv₀0, hv₀1⟩) h
  let ψ' : (Fin 3 → E) → ℝ := fun u => if L.IsOrderedFace u then ψ u else 0
  have hψ' : ψ' ∈ cocycles L ⊥ 2 := by
    refine ⟨⟨hψ.indicator isOrderedFace_comp_perm, fun u hu => if_neg hu, fun _ hu => hu.2.elim⟩,
      fun u hu => ?_⟩
    rw [coboundary_apply, ← hclosed u (hmem.2 hu), coboundary_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [ψ', if_pos (isOrderedFace_comp hu Fin.succAbove_right_injective)]
  have h0 : Λ ψ' = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun v hv => ?_) hsum
    simp only [Finset.mem_filter, mem_listings] at hv
    simp only [ψ', if_pos (hthree v hv.1 hv.2.1 hv.2.2.2)]
  obtain ⟨g, hg, hge⟩ := mem_coboundaries_of_two_sphere (fun _ => Iff.rfl) hL
    (card_verts _) hhc hhc' hm hm' hi hi' hkill hψ₀c hne hψ' h0
  exact ⟨g, hg.1, fun u hu => (hge u (hmem.1 hu)).symm.trans (if_pos (hmem.1 hu))⟩

end ShadowSignature
