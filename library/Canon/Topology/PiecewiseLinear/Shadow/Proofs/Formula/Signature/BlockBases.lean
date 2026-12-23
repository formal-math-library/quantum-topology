/-
Degree one on the blocks of a second derived subdivision, off the polyhedron.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChainCarriers
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.OffLinks

/-!
# Bases of blocks

Let `C₀` be a chain of faces of a full polyhedron with largest face `r`.  Off the polyhedron the
cell of the second derived subdivision that is dual to the centres of `C₀` retracts onto the
centres beyond `r` off the polyhedron: a closed function on it is exact when its reading there
is, and it is joined when they are.

## Main results

* `ShadowSignature.exists_reading`: the reading, with both directions.
* `ShadowSignature.isJoinedOn_block`: joining.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {X : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A pair of points of a set. -/
theorem pair_subset_of_mem {V : Set E} {a b : E} (ha : a ∈ V) (hb : b ∈ V) :
    ↑({a, b} : Finset E) ⊆ V := by
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact Set.insert_subset ha (Set.singleton_subset_iff.2 hb)

/-- The cell dual to the centres of a chain, off `X`. -/
def offBlock (K : SimplicialComplex ℝ E) (c c₁ : Finset E → E) (hc : IsCentreMap K c) (X : Set E)
    (C₀ : Finset (Finset E)) : Set E :=
  dualCell (derived K c hc) c₁ (C₀.image c) \ X

variable {hc : IsCentreMap K c} (hc₁ : IsCentreMap (derived K c hc) c₁) (hfull : fullSet K X = X)
  {C₀ : Finset (Finset E)} {r : Finset E} (hC₀ : IsFaceChain K C₀) (hr : r ∈ C₀)
  (hle : ∀ t ∈ C₀, t ⊆ r) (hrX : ↑r ⊆ X)

include hc₁ hfull in
/-- A centre of a face lies in the cell off `X` when the face names the cell and is off `X`. -/
theorem centre_mem_offBlock {d : Finset E} (hd : d ∈ (derived K c hc).faces)
    (hC : C₀.image c ⊆ d) (hoff : ∃ t ∈ K.faces, c t ∈ d ∧ ¬↑t ⊆ X) :
    c₁ d ∈ offBlock K c c₁ hc X C₀ := by
  refine ⟨?_, fun hX => ?_⟩
  · rw [dualCell_eq_chainSet]
    exact mem_iUnion₂.2 ⟨{d}, ⟨⟨by simpa using hd, by simp⟩, by simpa using hC⟩,
      subset_convexHull ℝ _ (by simp)⟩
  · obtain ⟨t, ht, htd, htX⟩ := hoff
    have h := (centre_mem_iff hc₁ (fullSet_derived hc hfull) hd).1 hX (Finset.mem_coe.2 htd)
    exact htX ((centre_mem_iff hc hfull ht).1 h)

include hc₁ hfull hC₀ hr hle hrX

/-- The faces whose centres are vertices of the cell off `X`. -/
theorem of_centre_mem_offBlock {d : Finset E} (hd : d ∈ (derived K c hc).faces)
    (h : c₁ d ∈ offBlock K c c₁ hc X C₀) :
    C₀.image c ⊆ d ∧ ∃ x ∈ d, x ∈ offCentres K c X r := by
  obtain ⟨hS, hX⟩ := h
  rw [dualCell_eq_chainSet] at hS
  have hC : C₀.image c ⊆ d := (mem_chainSet_iff hc₁ (C := {d}) ⟨by simpa using hd, by simp⟩
    (Finset.singleton_nonempty d) (by rw [Finset.image_singleton, openFace_singleton]; rfl)).1 hS
    (Finset.mem_coe.2 (Finset.mem_singleton_self d))
  refine ⟨hC, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨C, hC', -, rfl⟩ := mem_derived.1 hd
  refine hX ((centre_mem_iff hc₁ (fullSet_derived hc hfull) hd).2 fun x hx => ?_)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  refine (centre_mem_iff hc hfull (hC'.1 t ht)).2 (by_contra fun htX => ?_)
  obtain ⟨r', hr', he⟩ := Finset.mem_image.1 (hC (Finset.mem_image_of_mem c hr))
  obtain rfl := hc.injOn (hC'.1 r' hr') (hC₀.1 r hr) he
  refine hno _ (Finset.mem_image_of_mem c ht) ⟨t, ⟨hC'.1 t ht, ?_, htX⟩, rfl⟩
  rcases hC'.2 t ht r' hr' with h | h
  · exact absurd ((Finset.coe_subset.2 h).trans hrX) htX
  · exact h.ssubset_of_ne fun e => htX (e ▸ hrX)

omit hc₁ hfull hrX hr in
/-- Centres beyond the largest face in a chain make a face with those of the chain. -/
theorem union_mem_derived {s : Finset E} (hs : s ∈ (derived K c hc).faces)
    (hsV : ↑s ⊆ offCentres K c X r) : C₀.image c ∪ s ∈ (derived K c hc).faces := by
  obtain ⟨C, hC, hne, hCS, rfl⟩ := exists_chain_of_subset hc
    (S := {t | t ∈ K.faces ∧ r ⊂ t ∧ ¬(↑t : Set E) ⊆ X}) (fun _ h => h.1) hs hsV
  rw [← Finset.image_union]
  refine mem_derived.2 ⟨_, ⟨?_, ?_⟩, hne.mono Finset.subset_union_right, rfl⟩
  · intro t ht
    exact (Finset.mem_union.1 ht).elim (hC₀.1 t) (hC.1 t)
  · intro t ht u hu
    rcases Finset.mem_union.1 ht with ht | ht <;> rcases Finset.mem_union.1 hu with hu | hu
    · exact hC₀.2 t ht u hu
    · exact .inl ((hle t ht).trans (hCS (Finset.mem_coe.2 hu)).2.1.subset)
    · exact .inr ((hle u hu).trans (hCS (Finset.mem_coe.2 ht)).2.1.subset)
    · exact hC.2 t ht u hu

omit hrX hr in
/-- The vertex of the cell at some centres beyond its largest face is off `X`. -/
theorem centre_union_mem {s : Finset E} (hs : s ∈ (derived K c hc).faces)
    (hsV : ↑s ⊆ offCentres K c X r) :
    C₀.image c ∪ s ∈ (derived K c hc).faces ∧
      c₁ (C₀.image c ∪ s) ∈ offBlock K c c₁ hc X C₀ := by
  refine ⟨union_mem_derived hC₀ hle hs hsV,
    centre_mem_offBlock hc₁ hfull (union_mem_derived hC₀ hle hs hsV)
      Finset.subset_union_left ?_⟩
  obtain ⟨x, hx⟩ := (derived K c hc).nonempty_of_mem_faces hs
  obtain ⟨t, ⟨ht, -, htX⟩, rfl⟩ := hsV (Finset.mem_coe.2 hx)
  exact ⟨t, ht, Finset.mem_union_right _ hx, htX⟩

omit hr hle hrX hfull hC₀ in
/-- A pair of comparable faces gives a face through their centres. -/
theorem pair_mem_second {d d' : Finset E} (hd : d ∈ (derived K c hc).faces)
    (hd' : d' ∈ (derived K c hc).faces) (h : d ⊆ d') :
    ({c₁ d, c₁ d'} : Finset E) ∈ (derived (derived K c hc) c₁ hc₁).faces :=
  mem_derived.2 ⟨{d, d'}, ⟨by simp [hd, hd'], by simp [h]⟩, by simp, by simp⟩

variable {ψ : E → E → ℝ}
  (hψ : IsClosedOn (derived (derived K c hc) c₁ hc₁) (offBlock K c c₁ hc X C₀) ψ)
include hψ

omit hr hle hrX hC₀ hfull in
/-- A closed function adds up along nested faces. -/
theorem add_eq_of_nested {d d' d'' : Finset E} (hd : d ∈ (derived K c hc).faces)
    (hd' : d' ∈ (derived K c hc).faces) (hd'' : d'' ∈ (derived K c hc).faces) (h : d ⊆ d')
    (h' : d' ⊆ d'') (hV : c₁ d ∈ offBlock K c c₁ hc X C₀)
    (hV' : c₁ d' ∈ offBlock K c c₁ hc X C₀) (hV'' : c₁ d'' ∈ offBlock K c c₁ hc X C₀) :
    ψ (c₁ d) (c₁ d') + ψ (c₁ d') (c₁ d'') = ψ (c₁ d) (c₁ d'') :=
  hψ _ (mem_derived.2 ⟨{d, d', d''}, ⟨by simp [hd, hd', hd''],
      by simp [h, h', h.trans h']⟩, by simp, rfl⟩)
    (by
      rw [Finset.coe_image]
      rintro _ ⟨u, hu, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> assumption) _ (by simp) _ (by simp) _ (by simp)

omit hψ in
/-- The reading beyond the largest face of a function on the cell. -/
abbrev reading (_ : IsCentreMap (derived K c hc) c₁) (C₀ : Finset (Finset E)) (ψ : E → E → ℝ)
    (x y : E) : ℝ :=
  ψ (c₁ (C₀.image c ∪ {x})) (c₁ (C₀.image c ∪ {x, y})) +
    ψ (c₁ (C₀.image c ∪ {x, y})) (c₁ (C₀.image c ∪ {y}))

omit hr hrX in
/-- The reading through any larger face. -/
theorem reading_eq {x y : E} (hx : x ∈ offCentres K c X r) (hy : y ∈ offCentres K c X r)
    {d : Finset E} (hd : d ∈ (derived K c hc).faces) (hdC : C₀.image c ∪ {x, y} ⊆ d) :
    reading hc₁ C₀ ψ x y = ψ (c₁ (C₀.image c ∪ {x})) (c₁ d) -
      ψ (c₁ (C₀.image c ∪ {y})) (c₁ d) := by
  have hxy : ({x, y} : Finset E) ∈ (derived K c hc).faces := (derived K c hc).down_closed hd
    (Finset.subset_union_right.trans hdC) (by simp)
  have hV : ↑({x, y} : Finset E) ⊆ offCentres K c X r := by simp [Set.insert_subset_iff, hx, hy]
  have hone : ∀ u ∈ ({x, y} : Finset E), C₀.image c ∪ {u} ∈ (derived K c hc).faces ∧
      c₁ (C₀.image c ∪ {u}) ∈ offBlock K c c₁ hc X C₀ := fun u hu =>
    centre_union_mem hc₁ hfull hC₀ hle
      ((derived K c hc).down_closed hxy (by simpa using hu) (Finset.singleton_nonempty u))
      (by simpa using hV (Finset.mem_coe.2 hu))
  obtain ⟨hu, huV⟩ := centre_union_mem hc₁ hfull hC₀ hle hxy hV
  have hdV : c₁ d ∈ offBlock K c c₁ hc X C₀ := by
    obtain ⟨t, ⟨ht, -, htX⟩, rfl⟩ := hx
    exact centre_mem_offBlock hc₁ hfull hd (Finset.subset_union_left.trans hdC)
      ⟨t, ht, hdC (by simp), htX⟩
  obtain ⟨hx', hxV⟩ := hone x (by simp)
  obtain ⟨hy', hyV⟩ := hone y (by simp)
  have hsx : C₀.image c ∪ {x} ⊆ C₀.image c ∪ {x, y} :=
    Finset.union_subset_union_right (by simp)
  have hsy : C₀.image c ∪ {y} ⊆ C₀.image c ∪ {x, y} :=
    Finset.union_subset_union_right (by simp)
  have h₁ := add_eq_of_nested hc₁ hψ hx' hu hd hsx hdC hxV huV hdV
  have h₂ := add_eq_of_nested hc₁ hψ hy' hu hd hsy hdC hyV huV hdV
  have h₃ := hψ.symm (pair_mem_second hc₁ hy' hu hsy) (pair_subset_of_mem hyV huV)
    (x := c₁ (C₀.image c ∪ {y})) (y := c₁ (C₀.image c ∪ {x, y})) (by simp) (by simp)
  rw [reading]
  linarith

omit hr hrX in
/-- **The reading of a closed function is closed.** -/
theorem isClosedOn_reading :
    IsClosedOn (derived K c hc) (offCentres K c X r) (reading hc₁ C₀ ψ) := by
  intro s hs hsV x hx y hy w hw
  obtain ⟨hT, -⟩ := centre_union_mem hc₁ hfull hC₀ hle hs hsV
  have h : ∀ u ∈ s, ∀ v ∈ s, C₀.image c ∪ {u, v} ⊆ C₀.image c ∪ s := fun u hu v hv =>
    Finset.union_subset_union_right (by simp [Finset.insert_subset_iff, hu, hv])
  rw [reading_eq hc₁ hfull hC₀ hle hψ (hsV hx) (hsV hy) hT (h x hx y hy),
    reading_eq hc₁ hfull hC₀ hle hψ (hsV hy) (hsV hw) hT (h y hy w hw),
    reading_eq hc₁ hfull hC₀ hle hψ (hsV hx) (hsV hw) hT (h x hx w hw)]
  ring

/-- **A function with exact reading is exact.** -/
theorem isExactOn_of_reading
    (h : IsExactOn (derived K c hc) (offCentres K c X r) (reading hc₁ C₀ ψ)) :
    IsExactOn (derived (derived K c hc) c₁ hc₁) (offBlock K c c₁ hc X C₀) ψ := by
  classical
  obtain ⟨P, hP⟩ := h
  choose! pick hpick using fun d (hd : d ∈ (derived K c hc).faces)
    (h : c₁ d ∈ offBlock K c c₁ hc X C₀) =>
      (of_centre_mem_offBlock hc₁ hfull hC₀ hr hle hrX hd h).2
  let G : Finset E → ℝ := fun d =>
    P (pick d) + ψ (c₁ (C₀.image c ∪ {pick d})) (c₁ d)
  refine ⟨fun q => if h : ∃ d ∈ (derived K c hc).faces, c₁ d = q then G h.choose else 0,
    fun s hs hsV u hu v hv => ?_⟩
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hs
  have hval : ∀ d ∈ C, (if h : ∃ d' ∈ (derived K c hc).faces, c₁ d' = c₁ d then G h.choose
      else 0) = G d := fun d hd => by
    have hex : ∃ d' ∈ (derived K c hc).faces, c₁ d' = c₁ d := ⟨d, hC.1 d hd, rfl⟩
    rw [dif_pos hex, hc₁.injOn hex.choose_spec.1 (hC.1 d hd) hex.choose_spec.2]
  have key : ∀ d ∈ C, ∀ d' ∈ C, d ⊆ d' → ψ (c₁ d) (c₁ d') = G d' - G d := by
    intro d hd d' hd' hdd'
    have hdV := hsV (Finset.mem_coe.2 (Finset.mem_image_of_mem c₁ hd))
    have hdV' := hsV (Finset.mem_coe.2 (Finset.mem_image_of_mem c₁ hd'))
    obtain ⟨hx, hxV⟩ := hpick d (hC.1 d hd) hdV
    obtain ⟨hy, hyV⟩ := hpick d' (hC.1 d' hd') hdV'
    have hCd := (of_centre_mem_offBlock hc₁ hfull hC₀ hr hle hrX (hC.1 d hd) hdV).1
    obtain ⟨hxf, hxm⟩ := centre_union_mem hc₁ hfull hC₀ hle
      ((derived K c hc).down_closed (hC.1 d hd) (Finset.singleton_subset_iff.2 hx)
        (Finset.singleton_nonempty _)) (by simpa using hxV)
    have hxd : C₀.image c ∪ {pick d} ⊆ d :=
      Finset.union_subset hCd (Finset.singleton_subset_iff.2 hx)
    have hsub : C₀.image c ∪ {pick d, pick d'} ⊆ d' := Finset.union_subset (hCd.trans hdd')
      (by simp [Finset.insert_subset_iff, hdd' hx, hy])
    have h₁ := reading_eq hc₁ hfull hC₀ hle hψ hxV hyV (hC.1 d' hd') hsub
    rw [hP _ ((derived K c hc).down_closed (hC.1 d' hd')
      (Finset.subset_union_right.trans hsub) (by simp))
      (pair_subset_of_mem hxV hyV) _ (by simp) _ (by simp)] at h₁
    have h₂ := add_eq_of_nested hc₁ hψ hxf (hC.1 d hd) (hC.1 d' hd') hxd hdd' hxm hdV hdV'
    simp only [G]
    linarith
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hv
  beta_reduce
  rw [hval d hd, hval d' hd']
  rcases hC.2 d hd d' hd' with h | h
  · exact key d hd d' hd' h
  · rw [hψ.symm hs hsV hv hu, key d' hd' d hd h]
    ring

omit hrX in
/-- **A function exact on a smaller cell has exact reading beyond its largest face.** -/
theorem isExactOn_reading_of_sub {C₁ : Finset (Finset E)} {σ : Finset E}
    (hC₁ : IsFaceChain K C₁) (hle₁ : ∀ t ∈ C₁, t ⊆ σ)
    (hsub : C₀ ⊆ C₁)
    (h : IsExactOn (derived (derived K c hc) c₁ hc₁) (offBlock K c c₁ hc X C₁) ψ) :
    IsExactOn (derived K c hc) (offCentres K c X σ) (reading hc₁ C₀ ψ) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun x => P (c₁ (C₁.image c ∪ {x})) -
    ψ (c₁ (C₀.image c ∪ {x})) (c₁ (C₁.image c ∪ {x})), fun s hs hsV x hx y hy => ?_⟩
  have hVV : offCentres K c X σ ⊆ offCentres K c X r :=
    image_mono fun t ⟨ht, hσt, htX⟩ => ⟨ht, (hle₁ r (hsub hr)).trans_ssubset hσt, htX⟩
  have hxy : ({x, y} : Finset E) ∈ (derived K c hc).faces := (derived K c hc).down_closed hs
    (by simp [Finset.insert_subset_iff, hx, hy]) (by simp)
  have hV : ↑({x, y} : Finset E) ⊆ offCentres K c X σ := by
    simp [Set.insert_subset_iff, hsV hx, hsV hy]
  obtain ⟨hT, hTV⟩ := centre_union_mem hc₁ hfull hC₁ hle₁ hxy hV
  have hTV₀ : c₁ (C₁.image c ∪ {x, y}) ∈ offBlock K c c₁ hc X C₀ :=
    ⟨dualCell_anti (Finset.image_subset_image hsub) hTV.1, hTV.2⟩
  have step : ∀ u ∈ ({x, y} : Finset E),
      ψ (c₁ (C₀.image c ∪ {u})) (c₁ (C₁.image c ∪ {x, y})) =
        ψ (c₁ (C₀.image c ∪ {u})) (c₁ (C₁.image c ∪ {u})) +
          (P (c₁ (C₁.image c ∪ {x, y})) - P (c₁ (C₁.image c ∪ {u}))) := fun u hu => by
    have hu' : ({u} : Finset E) ∈ (derived K c hc).faces := (derived K c hc).down_closed hxy
      (by simpa using hu) (Finset.singleton_nonempty u)
    have huV : u ∈ offCentres K c X σ := hV (Finset.mem_coe.2 hu)
    obtain ⟨h₀, h₀V⟩ := centre_union_mem hc₁ hfull hC₀ hle hu' (by simpa using hVV huV)
    obtain ⟨h₁, h₁V⟩ := centre_union_mem hc₁ hfull hC₁ hle₁ hu' (by simpa using huV)
    have hs₁ : C₁.image c ∪ {u} ⊆ C₁.image c ∪ {x, y} :=
      Finset.union_subset_union_right (by simpa using hu)
    rw [← hP _ (pair_mem_second hc₁ h₁ hT hs₁) (pair_subset_of_mem h₁V hTV)
      _ (by simp) _ (by simp)]
    exact (add_eq_of_nested hc₁ hψ h₀ h₁ hT
      (Finset.union_subset_union_left (Finset.image_subset_image hsub)) hs₁ h₀V
      ⟨dualCell_anti (Finset.image_subset_image hsub) h₁V.1, h₁V.2⟩ hTV₀).symm
  rw [reading_eq hc₁ hfull hC₀ hle hψ (hVV (hsV hx)) (hVV (hsV hy)) hT
    (Finset.union_subset_union_left (Finset.image_subset_image hsub)),
    step x (by simp), step y (by simp)]
  ring

omit hψ in
/-- **The cell off `X` is joined when the centres beyond its largest face are.** -/
theorem isJoinedOn_block (h : IsJoinedOn (derived K c hc) (offCentres K c X r)) :
    IsJoinedOn (derived (derived K c hc) c₁ hc₁) (offBlock K c c₁ hc X C₀) := by
  classical
  intro P hP u hu huV v hv hvV
  have hdown : ∀ u ∈ (derived (derived K c hc) c₁ hc₁).vertices,
      u ∈ offBlock K c c₁ hc X C₀ → ∃ x ∈ (derived K c hc).vertices,
        x ∈ offCentres K c X r ∧ P u = P (c₁ (C₀.image c ∪ {x})) := by
    intro u hu huV
    obtain ⟨d, hd, rfl⟩ := (singleton_mem_derived (hc := hc₁)).1 hu
    obtain ⟨hCd, x, hx, hxV⟩ := of_centre_mem_offBlock hc₁ hfull hC₀ hr hle hrX hd huV
    have hx' : ({x} : Finset E) ∈ (derived K c hc).faces := (derived K c hc).down_closed hd
      (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)
    obtain ⟨h₁, h₁V⟩ := centre_union_mem hc₁ hfull hC₀ hle hx' (by simpa using hxV)
    exact ⟨x, hx', hxV, hP _ (pair_mem_second hc₁ h₁ hd (Finset.union_subset hCd
      (Finset.singleton_subset_iff.2 hx))) (pair_subset_of_mem h₁V huV)
      _ (by simp) _ (by simp)⟩
  obtain ⟨x, hx, hxV, ex⟩ := hdown u hu huV
  obtain ⟨y, hy, hyV, ey⟩ := hdown v hv hvV
  rw [ex, ey]
  refine h (fun x => P (c₁ (C₀.image c ∪ {x}))) (fun s hs hsV a ha b hb => ?_) x hx hxV y hy hyV
  have hab : ({a, b} : Finset E) ∈ (derived K c hc).faces := (derived K c hc).down_closed hs
    (by simp [Finset.insert_subset_iff, ha, hb]) (by simp)
  obtain ⟨hT, hTV⟩ := centre_union_mem hc₁ hfull hC₀ hle hab
    (pair_subset_of_mem (hsV ha) (hsV hb))
  have key : ∀ w ∈ ({a, b} : Finset E),
      P (c₁ (C₀.image c ∪ {w})) = P (c₁ (C₀.image c ∪ {a, b})) := fun w hw => by
    have hw' : w ∈ s := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ha
      · exact Finset.mem_singleton.1 hw ▸ hb
    obtain ⟨h₁, h₁V⟩ := centre_union_mem hc₁ hfull hC₀ hle
      ((derived K c hc).down_closed hs (by simpa using hw') (Finset.singleton_nonempty w))
      (by simpa using hsV hw')
    exact hP _ (pair_mem_second hc₁ h₁ hT (Finset.union_subset_union_right (by simpa using hw)))
      (pair_subset_of_mem h₁V hTV) _ (by simp) _ (by simp)
  exact (key a (by simp)).trans (key b (by simp)).symm

end ShadowSignature
