/-
The sum of the prisms over a block and over its reflection.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.OffLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.PushPotential

/-!
# Reflected blocks

Let a map preserve the blocks and cells of a flat polyhedron off it, and let the generators round
the triangles change by differences when their reflections are added.  Then the prism on a cocycle
and its reflection add up to a difference on every block, and at a flag of a triangle twice the
value of the cocycle is the turning times the value round the triangle, up to constants of the
pairs of faces.

## Main definitions and results

* `ShadowSignature.IsReflectedSubdivision`: the map and a subdivision adapted to it.
* `ShadowSignature.isExactOn_reflected_block`: the sum is exact on blocks.
* `ShadowSignature.exists_flag_constants`: the values at flags.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}

/-- The map `H` preserves the cells of `X` off it; `M` is a subdivision of the second derived one
that keeps its vertices and its classes, on which `H` sends simplices into simplices. -/
structure IsReflectedSubdivision (hc₁ : IsCentreMap (derived K c hc) c₁) (X : Set E) (H : E → E)
    (M : SimplicialComplex ℝ E) (r : E → E) : Prop where
  classes : ∀ C₀, IsFaceChain K C₀ → IsOffSubdivision (derived (derived K c hc) c₁ hc₁) M r
    (dualCell (derived K c hc) c₁ (C₀.image c)) X
  vertices_mem : ∀ v, {v} ∈ (derived (derived K c hc) c₁ hc₁).faces → {v} ∈ M.faces
  mapsTo : ∀ C₀, IsFaceChain K C₀ → (∀ t ∈ C₀, ↑t ⊆ X) → (∃ t ∈ C₀, t.card ≤ 2) →
    MapsTo H (dualCell (derived K c hc) c₁ (C₀.image c) \ X)
      (dualCell (derived K c hc) c₁ (C₀.image c) \ X)
  adapted : ∀ τ ∈ K.faces, ↑τ ⊆ X → τ.card ≤ 2 → ∀ s ∈ M.faces,
    ↑s ⊆ dualCell (derived K c hc) c₁ {c τ} →
      ∃ d ∈ (derived K c hc).faces, H '' convexHull ℝ (s : Set E) ⊆ convexHull ℝ (d : Set E)

/-- The prism between the pushes and its reflection. -/
def reflectedPrism (K : SimplicialComplex ℝ E) (c : Finset E → E) (φ : (Fin 3 → E) → ℝ)
    (H : E → E) (p q : E) : ℝ :=
  prism φ (pushLow K c) (pushUp K c) p q + prism φ (pushLow K c) (pushUp K c) (H p) (H q)

variable {hc₁ : IsCentreMap (derived K c hc) c₁} {H : E → E} {M : SimplicialComplex ℝ E}
  {r : E → E} (hM : IsReflectedSubdivision hc₁ X H M r) (hfull : fullSet K X = X)
  {L : SimplicialComplex ℝ E} {φ : (Fin 3 → E) → ℝ}
  (hφ : φ ∈ cocycles (derived K c hc) L 2)
include hM

/-- A face of the subdivision lies in a simplex of the first derived one. -/
theorem exists_hull {τ : Finset E} (hτ : τ ∈ K.faces) {s : Finset E} (hs : s ∈ M.faces) :
    ∃ d ∈ (derived K c hc).faces, (s : Set E) ⊆ convexHull ℝ (d : Set E) := by
  obtain ⟨t, ht, hst, -⟩ := (hM.classes {τ} ⟨fun t ht => by rwa [Finset.mem_singleton.1 ht],
    fun t ht u hu => .inl (by rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 hu])⟩).2.2.2.1 s hs
  obtain ⟨d, hd, htd⟩ := (isSubdivision_derived hc₁).exists_face t ht
  exact ⟨d, hd, (subset_convexHull ℝ _).trans
    (hst.trans (convexHull_min htd (convex_convexHull ℝ _)))⟩

variable (hsupp : ∀ u, (∀ i, u i ∉ centresIn K c X) → φ u = 0)
include hfull hφ hsupp

/-- The sum of the prisms is closed on a block off the polyhedron. -/
theorem isClosedOn_reflected {τ : Finset E} (hτ : τ ∈ K.faces) (hτX : ↑τ ⊆ X)
    (hτ2 : τ.card ≤ 2) :
    IsClosedOn M (dualCell (derived K c hc) c₁ {c τ} \ X) (reflectedPrism K c φ H) := by
  have h₁ := isClosedOn_push hc₁ hφ hsupp hfull hτ hτX hτ2 (g := id) (M := M)
    (V := dualCell (derived K c hc) c₁ {c τ} \ X) (fun _ h => h)
    fun s hs _ => by simpa using exists_hull hM hτ hs
  have h₂ := isClosedOn_push hc₁ hφ hsupp hfull hτ hτX hτ2 (g := H) (M := M)
    (V := dualCell (derived K c hc) c₁ {c τ} \ X)
    (fun x hx => by
      simpa using hM.mapsTo {τ} ⟨fun t ht => by rwa [Finset.mem_singleton.1 ht],
        fun t ht u hu => .inl (by rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 hu])⟩
        (by simpa using hτX) ⟨τ, Finset.mem_singleton_self τ, hτ2⟩ (by simpa using hx))
    fun s hs hsV => (hM.adapted τ hτ hτX hτ2 s hs (hsV.trans sdiff_subset)).imp fun d h =>
      ⟨h.1, (image_mono (subset_convexHull ℝ _)).trans h.2⟩
  intro s hs hsV x hx y hy z hz
  have := h₁ s hs hsV x hx y hy z hz
  have := h₂ s hs hsV x hx y hy z hz
  simp only [reflectedPrism, id_eq] at *
  linarith

section Junctions

variable {u : E → E → ℝ} {m : ℝ} {τ σ : Finset E} (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces)
  (hτσ : τ ⊆ σ) (hσX : ↑σ ⊆ X) (hτ2 : τ.card ≤ 2) {η h : E → ℝ}
  (hη : ∀ s ∈ (derived K c hc).faces, ↑s ⊆ offCentres K c X σ → ∀ x ∈ s, ∀ y ∈ s,
    φ ![c σ, x, y] - m * u x y = η y - η x)
  (hh : ∀ s ∈ M.faces, ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
    u (pushUp K c p) (pushUp K c q) + u (pushUp K c (H p)) (pushUp K c (H q)) = h q - h p)
include hτ hσ hτσ hσX hτ2 hη hh

omit hsupp in
/-- **On the cell of a triangle the sum of the prisms is a difference.** -/
theorem reflectedPrism_junction {s : Finset E} (hs : s ∈ M.faces)
    (hsJ : ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X) {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    reflectedPrism K c φ H p q =
      (m * h q + η (pushUp K c q) + η (pushUp K c (H q)) + junctionPotential K c φ τ σ q +
          junctionPotential K c φ τ σ (H q)) -
        (m * h p + η (pushUp K c p) + η (pushUp K c (H p)) + junctionPotential K c φ τ σ p +
          junctionPotential K c φ τ σ (H p)) := by
  have hmaps : MapsTo H (dualCell (derived K c hc) c₁ {c τ, c σ} \ X)
      (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) := by
    simpa using hM.mapsTo {τ, σ} ⟨by simp [hτ, hσ], by simp [hτσ]⟩
      (by simp [(Finset.coe_subset.2 hτσ).trans hσX, hσX]) ⟨τ, by simp, hτ2⟩
  have hup : ∀ {x}, x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
      pushUp K c x ∈ offCentres K c X σ := fun hx =>
    pushUp_mem_offCentres hc₁ hσ (dualCell_anti (by simp) hx.1) hfull hσX hx.2
  have key : ∀ {x y : E} {d : Finset E}, d ∈ (derived K c hc).faces →
      x ∈ convexHull ℝ (d : Set E) → y ∈ convexHull ℝ (d : Set E) →
      x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
      y ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
      prism φ (pushLow K c) (pushUp K c) x y = m * u (pushUp K c x) (pushUp K c y) +
        (η (pushUp K c y) + junctionPotential K c φ τ σ y) -
        (η (pushUp K c x) + junctionPotential K c φ τ σ x) := fun {x y d} hd hxd hyd hx hy => by
    have hsub : ({pushUp K c x, pushUp K c y} : Finset E) ⊆ d :=
      Finset.insert_subset (push_mem hd hxd).2 (Finset.singleton_subset_iff.2 (push_mem hd hyd).2)
    have he := hη _ ((derived K c hc).down_closed hd hsub (Finset.insert_nonempty _ _))
      (pair_subset_of_mem (hup hx) (hup hy)) (pushUp K c x) (by simp) (pushUp K c y) (by simp)
    rw [prism_push_eq hc₁ hφ hτ hτ2 hσ hd hxd hyd hx.1 hy.1]
    linarith
  obtain ⟨d, hd, hsd⟩ := exists_hull hM hτ hs
  obtain ⟨d', hd', hsd'⟩ := hM.adapted τ hτ ((Finset.coe_subset.2 hτσ).trans hσX) hτ2 s hs
    ((hsJ.trans sdiff_subset).trans (dualCell_anti (by simp)))
  have h₁ := key hd (hsd hp) (hsd hq) (hsJ hp) (hsJ hq)
  have h₂ := key hd' (hsd' (mem_image_of_mem H (subset_convexHull ℝ _ hp)))
    (hsd' (mem_image_of_mem H (subset_convexHull ℝ _ hq)))
    (hmaps (hsJ hp)) (hmaps (hsJ hq))
  have h₃ := congrArg (fun z => m * z) (hh s hs hsJ p hp q hq)
  simp only [reflectedPrism, mul_add, mul_sub] at *
  linarith

end Junctions

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite)
  (hX : IsFlatSimpleSubpolyhedron X K.space)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  {u : Finset E → E → E → ℝ} {m : Finset E → ℝ} {h : Finset E → Finset E → E → ℝ}
  (hm : ∀ σ ∈ K.faces, ↑σ ⊆ X → σ.card = 3 →
    IsExactOn (derived K c hc) (offCentres K c X σ) fun x y => φ ![c σ, x, y] - m σ * u σ x y)
  (hh : ∀ τ ∈ K.faces, ∀ σ ∈ K.faces, τ ⊂ σ → ↑σ ⊆ X → σ.card = 3 → ∀ s ∈ M.faces,
    ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
      u σ (pushUp K c p) (pushUp K c q) + u σ (pushUp K c (H p)) (pushUp K c (H q)) =
        h τ σ q - h τ σ p)
include hK hX h3 hm hh

/-- **The sum of the prisms is exact on each block off the polyhedron.** -/
theorem isExactOn_reflected_block {τ : Finset E} (hτ : τ ∈ K.faces) (hτX : ↑τ ⊆ X)
    (hτ2 : τ.card ≤ 2) :
    IsExactOn M (dualCell (derived K c hc) c₁ {c τ} \ X) (reflectedPrism K c φ H) := by
  have hC₀ : IsFaceChain K {τ} := ⟨fun t ht => by rwa [Finset.mem_singleton.1 ht],
    fun t ht u hu => .inl (by rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 hu])⟩
  have hle : ∀ t ∈ ({τ} : Finset (Finset E)), t ⊆ τ := by simp
  have hblock : offBlock K c c₁ hc X {τ} = dualCell (derived K c hc) c₁ {c τ} \ X := by
    simp [offBlock]
  obtain ⟨-, -, hrf, -, hup, -, -⟩ := hM.classes {τ} hC₀
  rw [Finset.image_singleton] at hrf hup
  obtain ⟨ψ, hψ, hψe⟩ := hup _ (isClosedOn_reflected hM hfull hφ hsupp hτ hτX hτ2)
  have hψ' : IsClosedOn (derived (derived K c hc) c₁ hc₁) (offBlock K c c₁ hc X {τ}) ψ :=
    hblock ▸ hψ
  have hread := isClosedOn_reading hc₁ hfull hC₀ hle hψ'
  have htri : ∀ σ ∈ K.faces, τ ⊂ σ → ↑σ ⊆ X → σ.card = 3 →
      IsExactOn (derived K c hc) (centresBeyond K c σ) (reading hc₁ {τ} ψ) := by
    intro σ hσ hτσ hσX hσ3
    have hC₁ : IsFaceChain K {τ, σ} := ⟨by simp [hτ, hσ], by simp [hτσ.subset]⟩
    have hsubV : dualCell (derived K c hc) c₁ (({τ, σ} : Finset (Finset E)).image c) \ X ⊆
        dualCell (derived K c hc) c₁ {c τ} \ X :=
      sdiff_subset_sdiff_left (dualCell_anti (by simp))
    obtain ⟨-, -, -, -, -, hdown, -⟩ := hM.classes _ hC₁
    obtain ⟨η, hη⟩ := hm σ hσ hσX hσ3
    have hG : IsExactOn M (dualCell (derived K c hc) c₁ (({τ, σ} : Finset (Finset E)).image c) \ X)
        (reflectedPrism K c φ H) := by
      refine ⟨fun x => m σ * h τ σ x + η (pushUp K c x) + η (pushUp K c (H x)) +
        junctionPotential K c φ τ σ x + junctionPotential K c φ τ σ (H x),
        fun s hs hsV p hp q hq => ?_⟩
      rw [Finset.image_insert, Finset.image_singleton] at hsV
      exact reflectedPrism_junction hM hfull hφ hτ hσ hτσ.subset hσX hτ2
        (fun s hs hsV x hx y hy => hη s hs hsV x hx y hy) (hh τ hτ σ hσ hτσ hσX hσ3) hs hsV hp hq
    rw [centresBeyond_triangle h3 hσ3]
    refine isExactOn_reading_of_sub hc₁ hfull hC₀ (Finset.mem_singleton_self τ) hle hψ' hC₁
      (by simp [hτσ.subset]) (by simp) (hdown ψ (fun s hs hsV => hψ s hs (hsV.trans hsubV)) ?_)
    exact (hG.sub (hψe.mono hsubV)).congr fun _ _ _ x _ y _ => by ring
  have hex := isExactOn_of_reading hc₁ hfull hC₀ (Finset.mem_singleton_self τ) hle hτX hψ' (by
    rcases (show τ.card = 1 ∨ τ.card = 2 by
      have := (K.nonempty_of_mem_faces hτ).card_pos; omega) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      exact isExactOn_off_vertex hc hK hX hfull h3 hτ (hτX (by simp)) hread htri
    · exact isExactOn_off_edge hc hK hX hfull h3 hτ hτX h2 hread htri)
  rw [hblock] at hex
  exact (hψe.add (hex.comp fun s hs hsV => ⟨_, (hrf s hs hsV).1, (hrf s hs hsV).2, subset_rfl⟩)
    ).congr fun _ _ _ x _ y _ => by ring

omit hM hfull hφ hsupp hK hX h3 hm hh [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A function that is constant on faces is constant on a joined part. -/
theorem exists_eq_const {V : Set E} (hV : IsJoinedOn M V) {f : E → ℝ}
    (hf : ∀ s ∈ M.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, f x = f y) :
    ∃ a, ∀ x ∈ M.vertices, x ∈ V → f x = a := by
  by_cases h : ∃ x ∈ M.vertices, x ∈ V
  · obtain ⟨x₀, h₀, h₀V⟩ := h
    exact ⟨f x₀, fun x hx hxV => hV f hf x hx hxV x₀ h₀ h₀V⟩
  · exact ⟨0, fun x hx hxV => absurd ⟨x, hx, hxV⟩ h⟩

omit hφ hsupp hm hh hK hX h3 [FiniteDimensional ℝ E] in
/-- The cell of a chain off the polyhedron stays joined. -/
theorem isJoinedOn_cell {C₀ : Finset (Finset E)} (hC₀ : IsFaceChain K C₀) {t : Finset E}
    (ht : t ∈ C₀) (hle : ∀ u ∈ C₀, u ⊆ t) (htX : ↑t ⊆ X)
    (hj : IsJoinedOn (derived K c hc) (offCentres K c X t)) :
    IsJoinedOn M (dualCell (derived K c hc) c₁ (C₀.image c) \ X) :=
  (hM.classes C₀ hC₀).2.2.2.2.2.2 (isJoinedOn_block hc₁ hfull hC₀ ht hle htX hj)

/-- **The values at the flags.** -/
theorem exists_flag_constants :
    ∃ (a : Finset E → Finset E → ℝ) (b : E → Finset E → ℝ),
      ∀ v e σ, {v} ∈ K.faces → e ∈ K.faces → σ ∈ K.faces → {v} ⊂ e → e ⊂ σ → ↑σ ⊆ X →
        e.card = 2 → σ.card = 3 → ∀ p ∈ M.vertices,
          p ∈ dualCell (derived K c hc) c₁ {c {v}, c e, c σ} \ X →
            2 * φ ![c {v}, c e, c σ] + m σ * (h e σ p - h {v} σ p) =
              b v e + a {v} σ - a e σ := by
  classical
  choose! F hF using fun τ (hτ : τ ∈ K.faces) (hτX : ↑τ ⊆ X) (hτ2 : τ.card ≤ 2) =>
    isExactOn_reflected_block hM hfull hφ hsupp hK hX h3 hm hh hτ hτX hτ2
  choose! η hη using hm
  let G : Finset E → Finset E → E → ℝ := fun τ σ x => m σ * h τ σ x + η σ (pushUp K c x) +
    η σ (pushUp K c (H x)) + junctionPotential K c φ τ σ x + junctionPotential K c φ τ σ (H x)
  have hA : ∀ τ σ, τ ∈ K.faces → σ ∈ K.faces → τ ⊂ σ → ↑σ ⊆ X → σ.card = 3 →
      ∃ a, ∀ x ∈ M.vertices, x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
        F τ x - G τ σ x = a := by
    intro τ σ hτ hσ hτσ hσX hσ3
    have hτX : (τ : Set E) ⊆ X := (Finset.coe_subset.2 hτσ.subset).trans hσX
    have hτ2 : τ.card ≤ 2 := by have := Finset.card_lt_card hτσ; omega
    refine exists_eq_const ?_ fun s hs hsV x hx y hy => ?_
    · have hj := isJoinedOn_cell hM hfull (C₀ := {τ, σ}) (t := σ)
        ⟨by simp [hτ, hσ], by simp [hτσ.subset]⟩ (by simp) (by simp [hτσ.subset]) hσX
        (centresBeyond_triangle (c := c) h3 hσ3 ▸ isJoinedOn_triangle hc hK hX hfull hσ hσX hσ3)
      simpa using hj
    · have h₁ := hF τ hτ hτX hτ2 s hs (hsV.trans (sdiff_subset_sdiff_left (dualCell_anti
        (by simp)))) x hx y hy
      rw [reflectedPrism_junction hM hfull hφ hτ hσ hτσ.subset hσX hτ2
        (hη σ hσ hσX hσ3) (hh τ hτ σ hσ hτσ hσX hσ3) hs hsV hx hy] at h₁
      simp only [G]
      linarith
  have hB : ∀ v e, {v} ∈ K.faces → e ∈ K.faces → {v} ⊂ e → ↑e ⊆ X → e.card = 2 →
      ∃ b, ∀ x ∈ M.vertices, x ∈ dualCell (derived K c hc) c₁ {c {v}, c e} \ X →
        F e x - F {v} x = b := by
    intro v e hv he hve heX he2
    refine exists_eq_const ?_ fun s hs hsV x hx y hy => ?_
    · have hj := isJoinedOn_cell hM hfull (C₀ := {{v}, e}) (t := e)
        ⟨by simp [hv, he], by simp [hve.subset (Finset.mem_singleton_self v)]⟩ (by simp)
        (by simp [hve.subset (Finset.mem_singleton_self v)]) heX
        (isJoinedOn_edge hc hK hX hfull h3 he heX he2)
      simpa using hj
    · have h₁ := hF e he heX he2.le s hs (hsV.trans (sdiff_subset_sdiff_left (dualCell_anti
        (by simp)))) x hx y hy
      have h₂ := hF {v} hv ((Finset.coe_subset.2 hve.subset).trans heX) (by simp) s hs
        (hsV.trans (sdiff_subset_sdiff_left (dualCell_anti (by simp)))) x hx y hy
      linarith
  choose! a ha using hA
  choose! b hb using hB
  refine ⟨a, b, fun v e σ hv he hσ hve heσ hσX he2 hσ3 p hp hpJ => ?_⟩
  have heX : (e : Set E) ⊆ X := (Finset.coe_subset.2 heσ.subset).trans hσX
  have h₁ := ha e σ he hσ heσ hσX hσ3 p hp ⟨dualCell_anti (by simp) hpJ.1, hpJ.2⟩
  have h₂ := ha {v} σ hv hσ (hve.trans heσ) hσX hσ3 p hp
    ⟨dualCell_anti (by simp [Finset.insert_subset_iff]) hpJ.1, hpJ.2⟩
  have h₃ := hb v e hv he hve heX he2 p hp
    ⟨dualCell_anti (by simp [Finset.insert_subset_iff]) hpJ.1, hpJ.2⟩
  have hHp : H p ∈ dualCell (derived K c hc) c₁ {c {v}, c e, c σ} \ X := by
    have hC : IsFaceChain K {{v}, e, σ} := ⟨by simp [hv, he, hσ],
      by simp [hve.subset (Finset.mem_singleton_self v), heσ.subset,
        heσ.subset (hve.subset (Finset.mem_singleton_self v))]⟩
    simpa using hM.mapsTo _ hC
      (by simp [show v ∈ X from heX (hve.subset (Finset.mem_singleton_self v)), heX, hσX])
      ⟨e, by simp, he2.le⟩ (by simpa using hpJ)
  have h₄ := junctionPotential_sub (σ := σ) (e := e) hc₁ hφ hv
    (dualCell_anti (t := {c {v}, c e, c σ}) (by simp) hpJ.1)
  have h₅ := junctionPotential_sub (σ := σ) (e := e) hc₁ hφ hv
    (dualCell_anti (t := {c {v}, c e, c σ}) (by simp) hHp.1)
  simp only [G] at h₁ h₂
  linarith

end ShadowSignature
