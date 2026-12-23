/-
The centres of the faces in a polyhedron among the vertices of a derived subdivision.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Collapse
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.DualChain
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.Setup

/-!
# Centres in a polyhedron

In the derived subdivision of a 4-manifold take the centres of the faces in a full polyhedron of
dimension two off the boundary.  They are closed downwards in the order of colours, miss the
boundary, each of colour two lies under a simplex of full dimension, chains with two of the three
edge sums zero are fixed by one value round each centre of a triangle, and, when the manifold
collapses onto the polyhedron, they carry the classes.

## Main results

* `ShadowSignature.centresIn`: the centres.
* `ShadowSignature.frontChain_eq_zero_of_value`: the rigidity round a triangle.
* `ShadowSignature.mem_coboundaries_of_vanish_on_fronts`: the classes.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {X : Set E}

/-- The centres of the faces of `K` in `X`. -/
def centresIn (K : SimplicialComplex ℝ E) (c : Finset E → E) (X : Set E) : Set E :=
  c '' (restrict K X).faces

omit [DecidableEq E] in
/-- A centre is one of those in `X` exactly when its face is in `X`. -/
theorem centre_mem_centresIn (hc : IsCentreMap K c) {r : Finset E} (hr : r ∈ K.faces) :
    c r ∈ centresIn K c X ↔ ↑r ⊆ X :=
  ⟨fun ⟨_, hs, h⟩ => hc.injOn hs.1 hr h ▸ hs.2, fun h => ⟨r, ⟨hr, h⟩, rfl⟩⟩

variable (hc : IsCentreMap K c)
include hc

/-- The centres in `X` are closed downwards in the order of colours. -/
theorem centresIn_down {s : Finset E}
    (hs : s ∈ (derived K c hc).faces) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : centreColour K c x < centreColour K c y) (hyA : y ∈ centresIn K c X) :
    x ∈ centresIn K c X := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
  have h := Fin.lt_def.1 hxy
  rw [centreColour_apply hc (hC.1 r hr), centreColour_apply hc (hC.1 t ht)] at h
  rw [centre_mem_centresIn hc (hC.1 t ht)] at hyA
  rw [centre_mem_centresIn hc (hC.1 r hr)]
  rcases hC.2 r hr t ht with h' | h'
  · exact (Finset.coe_subset.2 h').trans hyA
  · have := Finset.card_le_card h'
    omega

omit [DecidableEq E] in
/-- The centres in `X` lie in `X`. -/
theorem centresIn_subset (hfull : fullSet K X = X) : centresIn K c X ⊆ X := by
  rintro _ ⟨r, hr, rfl⟩
  rw [← hfull]
  exact mem_biUnion (x := r) hr (openFace_subset_convexHull r (hc r hr.1))

omit [DecidableEq E] in
/-- The centres in `X` have colours up to two. -/
theorem centreColour_le_two (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) {x : E}
    (hx : x ∈ centresIn K c X) : centreColour K c x ≤ 2 := by
  obtain ⟨r, hr, rfl⟩ := hx
  have := h3 r hr
  rw [Fin.le_def, centreColour_apply hc hr.1]
  show min 4 (r.card - 1) ≤ 2
  omega

/-- A centre of colour two in `X` is on a sorted simplex of full dimension. -/
theorem exists_sorted_through [FiniteDimensional ℝ E]
    (hKm : K.IsCombinatorialManifoldWithBoundary 4) {σ : E} (hσ : σ ∈ centresIn K c X)
    (h2 : centreColour K c σ = 2) :
    ∃ v, (derived K c hc).IsOrderedFace v ∧ centreColour K c ∘ v = id ∧ v 2 = σ := by
  obtain ⟨r, hr, rfl⟩ := hσ
  have hr3 : r.card = 3 := by
    have h := congrArg Fin.val h2
    rw [centreColour_apply hc hr.1] at h
    simp at h
    omega
  obtain ⟨t, ht, hrt, htc⟩ := exists_topFace (m := 3) hKm hr.1
  obtain ⟨p, hp, hpr⟩ := Shadow.exists_listing hr3
  have hq2 : (t \ r).card = 2 := by rw [Finset.card_sdiff_of_subset hrt]; omega
  obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.1 hq2
  have hpm : ∀ i, p i ∈ r := fun i => hpr ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
  have ha : a ∈ t ∧ a ∉ r := Finset.mem_sdiff.1 (hq ▸ Finset.mem_insert_self a {b})
  have hb : b ∈ t ∧ b ∉ r :=
    Finset.mem_sdiff.1 (hq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  let x : Fin 5 → E := ![p 0, p 1, p 2, a, b]
  have hxi : Function.Injective x := fun i j h => by
    have hna : ∀ i, p i ≠ a := fun i e => ha.2 (e ▸ hpm i)
    have hnb : ∀ i, p i ≠ b := fun i e => hb.2 (e ▸ hpm i)
    fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm, hp.eq_iff]
  have hxim : Finset.univ.image x = t := Finset.eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    fin_cases i <;> simp [x, ha.1, hb.1, hrt (hpm _)])
    (by rw [Finset.card_image_of_injective _ hxi, htc, Finset.card_univ, Fintype.card_fin])
  have hx : K.IsOrderedFace x := ⟨hxi, hxim.symm ▸ ht⟩
  refine ⟨flag c x, isOrderedFace_flag hx, funext (centreColour_flag hc hx), ?_⟩
  show c _ = c r
  rw [← hpr]
  rfl

/-- Fronts are flags of triangles in `X`. -/
theorem exists_flag_of_front {hK : (derived K c hc).faces.Finite} {t : Fin 3 → E}
    (ht : t ∈ fronts hK (centreColour K c) (centresIn K c X)) :
    ∃ x : Fin 3 → E, (restrict K X).IsOrderedFace x ∧ flag c x = t := by
  rw [mem_fronts] at ht
  have hr : ∀ i, ∃ r ∈ (restrict K X).faces, c r = t i := fun i => (ht.2 i).1
  choose r hrX hrt using hr
  have hcard : ∀ i, (r i).card = i + 1 := fun i => by
    have h := (ht.2 i).2
    rw [← hrt i, centreColour_apply hc (hrX i).1] at h
    have := (K.nonempty_of_mem_faces (hrX i).1).card_pos
    omega
  obtain ⟨C, hC, -, hCt⟩ := mem_derived.1 ht.1.2
  have hrC : ∀ i, r i ∈ C := fun i => by
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.1
      (hCt.symm ▸ Finset.mem_image_of_mem t (Finset.mem_univ i) : t i ∈ C.image c)
    rwa [hc.injOn (hrX i).1 (hC.1 s hs) ((hrt i).trans hst.symm)]
  have hsub : ∀ i j, i ≤ j → r i ⊆ r j := fun i j hij => by
    rcases hC.2 _ (hrC i) _ (hrC j) with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (by rw [hcard, hcard]; omega)]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard 0)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (r 0).card < (r 1).card by rw [hcard, hcard]; simp)
  obtain ⟨d, hd, hdb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (r 1).card < (r 2).card by rw [hcard, hcard]; simp)
  have ha1 : a ∈ r 1 := hsub 0 1 (by decide) (ha ▸ Finset.mem_singleton_self a)
  have hne : a ≠ b ∧ a ≠ d ∧ b ≠ d :=
    ⟨fun e => hba (ha ▸ e ▸ Finset.mem_singleton_self a), fun e => hdb (e ▸ ha1),
      fun e => hdb (e ▸ hb)⟩
  have hxi : Function.Injective ![a, b, d] := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have himg : ∀ i, (Finset.Iic i).image ![a, b, d] = r i := fun i => by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
      (by rw [hcard, card_image_Iic hxi])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    refine hsub k i (Finset.mem_Iic.1 hk) ?_
    fin_cases k
    exacts [ha ▸ Finset.mem_singleton_self a, hb, hd]
  refine ⟨![a, b, d], ⟨hxi, ?_⟩, funext fun i => (congrArg c (himg i)).trans (hrt i)⟩
  rw [show Finset.univ.image ![a, b, d] = r 2 from himg 2]
  exact hrX 2

/-- The flag of a triangle in `X` is a front. -/
theorem flag_mem_fronts {hK : (derived K c hc).faces.Finite} {x : Fin 3 → E}
    (hx : (restrict K X).IsOrderedFace x) :
    flag c x ∈ fronts hK (centreColour K c) (centresIn K c X) := by
  refine mem_fronts.2 ⟨isOrderedFace_flag ⟨hx.1, hx.2.1⟩,
    fun i => ⟨⟨_, image_Iic_mem hx i, rfl⟩, ?_⟩⟩
  rw [flag, centreColour_apply hc (image_Iic_mem hx i).1, card_image_Iic hx.1]
  omega

/-- A chain with the sums zero at the edges to a centre of colour two is fixed round it by one
value. -/
theorem frontChain_eq_zero_of_value {hK : (derived K c hc).faces.Finite}
    {m : (Fin 3 → E) → ℝ}
    (hj : ∀ j : Fin 3, j ≠ 2 → ∀ g : Fin 2 → E, ∑ t ∈ fronts hK (centreColour K c)
      (centresIn K c X) with t ∘ j.succAbove = g, m t = 0)
    (hval : ∀ σ ∈ centresIn K c X, centreColour K c σ = 2 →
      ∃ t ∈ fronts hK (centreColour K c) (centresIn K c X), t 2 = σ ∧ m t = 0) :
    ∀ t ∈ fronts hK (centreColour K c) (centresIn K c X), m t = 0 := by
  classical
  have hperm : ∀ (ρ : Equiv.Perm (Fin 3)) (j : Fin 2),
      (∀ i, i ≠ j.castSucc → (Finset.Iic i).image ρ = Finset.Iic i) →
        ρ = 1 ∨ ρ = Equiv.swap j.castSucc j.succ := by decide
  -- a step changes the sign
  have hstep : ∀ (x : Fin 3 → E) (j : Fin 2), (restrict K X).IsOrderedFace x →
      m (flag c (x ∘ Equiv.swap j.castSucc j.succ)) = -m (flag c x) := fun x j hx => by
    set x' := x ∘ Equiv.swap j.castSucc j.succ
    have hx' : (restrict K X).IsOrderedFace x' := (isOrderedFace_comp_perm x _).2 hx
    have hagree : ∀ i, i ≠ j.castSucc → flag c x' i = flag c x i := fun i hi => by
      show c _ = c _
      congr 1
      rw [← Finset.image_image]
      congr 1
      revert hi
      revert i
      fin_cases j <;> decide
    have h := hj j.castSucc (Fin.castSucc_lt_last j).ne (flag c x ∘ j.castSucc.succAbove)
    rw [show (fronts hK (centreColour K c) (centresIn K c X)).filter
        (fun t => t ∘ j.castSucc.succAbove = flag c x ∘ j.castSucc.succAbove) =
          {flag c x, flag c x'} from ?_, Finset.sum_pair ?_] at h
    · linarith
    · intro e
      have h' := congrFun (flag_injective hc ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩ e) j.castSucc
      simp only [x', Function.comp_apply, Equiv.swap_apply_left] at h'
      exact (Fin.castSucc_lt_succ (i := j)).ne (hx.1 h')
    · ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hte⟩
        obtain ⟨y, hy, rfl⟩ := exists_flag_of_front hc ht
        have heq : ∀ i, i ≠ j.castSucc →
            (Finset.Iic i).image y = (Finset.Iic i).image x := fun i hi => by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hc.injOn (image_Iic_mem hy _).1 (image_Iic_mem hx _).1 (congrFun hte k)
        have htop : Finset.univ.image y = Finset.univ.image x :=
          heq 2 (Fin.castSucc_lt_last j).ne.symm
        have hr : ∀ i, ∃ k, x k = y i := fun i => by
          have := htop ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
          simpa using this
        choose ρ hρ using hr
        set σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 fun a b e =>
          hy.1 (by rw [← hρ, ← hρ, e]))
        have hyx : y = x ∘ σ := funext fun i => (hρ i).symm
        rcases hperm σ j fun i hi => Finset.image_injective hx.1 (by
          rw [Finset.image_image, ← hyx]; exact heq i hi) with h | h
        · left; rw [hyx, h]; rfl
        · right; rw [hyx, h]
      · rintro (rfl | rfl)
        · exact ⟨flag_mem_fronts hc hx, rfl⟩
        · exact ⟨flag_mem_fronts hc hx',
            funext fun k => hagree _ (Fin.succAbove_ne _ k)⟩
  intro t ht
  obtain ⟨x, hx, rfl⟩ := exists_flag_of_front hc ht
  have h2 := (mem_fronts.1 ht).2 2
  obtain ⟨t₀, ht₀, ht₀2, hm₀⟩ := hval _ h2.1 (Fin.ext h2.2)
  obtain ⟨y, hy, rfl⟩ := exists_flag_of_front hc ht₀
  have htop : Finset.univ.image x = Finset.univ.image y :=
    hc.injOn (image_Iic_mem hx 2).1 (image_Iic_mem hy 2).1 ht₀2.symm
  have hr : ∀ i, ∃ k, y k = x i := fun i => by
    have := htop ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
    simpa using this
  choose ρ hρ using hr
  set σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 fun a b e =>
    hx.1 (by rw [← hρ, ← hρ, e]))
  have hxy : x = y ∘ σ := funext fun i => (hρ i).symm
  set s : Fin 2 → Equiv.Perm (Fin 3) := fun j => Equiv.swap j.castSucc j.succ
  have hall : ∀ π : Equiv.Perm (Fin 3),
      π = 1 ∨ π = s 0 ∨ π = s 1 ∨ π = s 0 * s 1 ∨ π = s 1 * s 0 ∨ π = s 0 * s 1 * s 0 := by
    decide
  have hnext : ∀ (π : Equiv.Perm (Fin 3)) (j : Fin 2), m (flag c (y ∘ π)) = 0 →
      m (flag c (y ∘ ⇑(π * s j))) = 0 := fun π j h => by
    have := hstep (y ∘ π) j ((isOrderedFace_comp_perm y π).2 hy)
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    linarith
  have h1 : m (flag c (y ∘ ⇑(1 : Equiv.Perm (Fin 3)))) = 0 := hm₀
  rw [hxy]
  rcases hall σ with e | e | e | e | e | e <;> rw [e]
  · exact h1
  · simpa using hnext 1 0 h1
  · simpa using hnext 1 1 h1
  · exact hnext _ 1 (by simpa using hnext 1 0 h1)
  · exact hnext _ 0 (by simpa using hnext 1 1 h1)
  · exact hnext _ 0 (hnext _ 1 (by simpa using hnext 1 0 h1))

/-- **The centres in `X` carry the classes.** -/
theorem mem_coboundaries_of_vanish_on_fronts {S L : SimplicialComplex ℝ E}
    (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hfull : fullSet K X = X)
    {hK : (derived K c hc).faces.Finite} (hS : S.faces.Finite) (hKS : K.space = S.space)
    (href : ∀ σ ∈ K.faces, ∃ s ∈ S.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E))
    (hcol : Relation.ReflTransGen IsElementaryCollapse S L) (hL : L.space = X)
    {χ : (Fin 3 → E) → ℝ} (hχ : χ ∈ cocycles (derived K c hc) ⊥ 2)
    (h0 : ∀ t ∈ fronts hK (centreColour K c) (centresIn K c X), χ t = 0) :
    χ ∈ coboundaries (derived K c hc) ⊥ 1 := by
  classical
  set R := restrict (derived K c hc) X
  have hRD : R.faces ⊆ (derived K c hc).faces := fun s hs => hs.1
  have hinj := injective_map_of_polyhedronCollapses (n := 1) hK hS
    ((isSubdivision_derived hc).space_eq.trans hKS)
    (fun σ hσ => by
      obtain ⟨t, ht, hst⟩ := (isSubdivision_derived hc).exists_openFace_subset hσ
      obtain ⟨s, hs, hts⟩ := href t ht
      exact ⟨s, hs, (convexHull_subset_of_openFace_subset hst).trans hts⟩)
    hcol hRD (by rw [space_restrict, fullSet_derived hc hfull, hL])
  have hzero : ∀ v, R.IsOrderedFace v → χ v = 0 := fun v hv => by
    have hcol : Function.Injective (centreColour K c ∘ v) := fun i j h =>
      hv.1 (injOn_centreColour hdim hv.2.1 (by simp) (by simp) h)
    have hA : ∀ i, v i ∈ centresIn K c X := fun i => by
      obtain ⟨C, hC, -, hCv⟩ := mem_derived.1 hv.2.1
      obtain ⟨r, hr, hrv⟩ := Finset.mem_image.1
        (hCv.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ i) : v i ∈ C.image c)
      rw [← hrv, centre_mem_centresIn hc (hC.1 r hr)]
      exact (centre_mem_iff hc hfull (hC.1 r hr)).1
        (hrv ▸ hv.2.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))
    have hlt : ∀ i, (centreColour K c (v i) : ℕ) < 3 := fun i => by
      have := Fin.le_def.1 (centreColour_le_two hc h3 (hA i))
      simp at this
      omega
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective
      (fun i => (⟨centreColour K c (v i), hlt i⟩ : Fin 3))
      (Finite.injective_iff_bijective.1 fun i j h => hcol (Fin.ext (by simpa using h)))
    have hfront : v ∘ π.symm ∈ fronts hK (centreColour K c) (centresIn K c X) :=
      mem_fronts.2 ⟨(isOrderedFace_comp_perm v _).2 ⟨hv.1, hv.2.1⟩,
        fun i => ⟨hA _, congrArg Fin.val (π.apply_symm_apply i)⟩⟩
    have h := h0 _ hfront
    rw [hχ.1.1 v π.symm] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast Units.ne_zero _)
  have hmap : (isPairMap_inclusion hRD).map 1
      (Submodule.Quotient.mk (⟨χ, hχ⟩ : cocycles (derived K c hc) ⊥ 2)) = 0 := by
    rw [IsPairMap.map_mk, Submodule.Quotient.mk_eq_zero]
    refine ⟨0, zero_mem _, fun v hv => ?_⟩
    show pullback R id 2 χ v = _
    rw [pullback_apply hv, Function.id_comp, hzero v hv, map_zero, Pi.zero_apply]
  have := hinj (hmap.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero] at this
  exact this

end ShadowSignature
