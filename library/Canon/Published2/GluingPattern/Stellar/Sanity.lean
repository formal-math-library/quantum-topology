/-
Tests for `Canon.Published2.GluingPattern.Stellar`.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.GluingPattern.Stellar

/-!
# Tests for the bipyramid and its subdivisions

* The vertices of each pattern can be named so that glued triangles have the same vertices and the
  four vertices of a tetrahedron are different.  The boundary triangles get the same vertices in the
  patterns that replace each other.
* The tetrahedra of the patterns of the 2-3 move and of the 1-4 move are the two sides of the move
  in the boundary of the 4-simplex, as in `DefectTQFT.simplexBoundaryBall`.
* The official 2-3 move exchanges the two patterns.
* The new vertex of the stellar moves is not on the boundary.
-/

namespace Published2.GluingPattern.StellarSanity

open Published2 GluingPattern

/-- The names `v` of the vertices of the tetrahedra and `w` of the vertices of the boundary
triangles are respected by the gluing, and the vertices of a tetrahedron have different names. -/
def IsNaming {τ β V : Type*} (P : GluingPattern τ β) (v : τ → Fin 4 → V) (w : β → Fin 4 → V) :
    Prop :=
  (∀ t, Function.Injective (v t)) ∧
    ∀ f c, c ≠ apex f → Sum.elim (fun f => v f.1) w (P.partner f) (P.vertexMap f c) =
      Sum.elim (fun f => v f.1) w f c

/-- The vertices of the boundary triangles of the bipyramid: the equator `0, 1, 2` and the poles
`3, 4`. -/
def bipyramidBoundary (b : Fin 2 × Fin 3) (c : Fin 4) : Fin 5 :=
  if c = b.2.castSucc then b.1.natAdd 3 else c.castSucc

/-- The vertices of the two tetrahedra. -/
def twoVertices (i : Fin 2) (c : Fin 4) : Fin 5 :=
  if c = 3 then i.natAdd 3 else c.castSucc

/-- The vertices of the three tetrahedra. -/
def threeVertices (k : Fin 3) (c : Fin 4) : Fin 5 :=
  if c = k.castSucc then 4 else c.castSucc

/-- The two tetrahedra form a bipyramid. -/
theorem isNaming_two : IsNaming twoBipyramid twoVertices bipyramidBoundary := by
  unfold IsNaming; decide +kernel

/-- The three tetrahedra form the same bipyramid: their boundary triangles have the same vertices.
-/
theorem isNaming_three : IsNaming threeBipyramid threeVertices bipyramidBoundary := by
  unfold IsNaming; decide +kernel

/-- The six tetrahedra form the same bipyramid, with the new vertex `5`. -/
theorem isNaming_faceStar : IsNaming faceStar
    (fun t c => if c = t.2.castSucc then 5 else (twoVertices t.1 c).castSucc)
    fun b c => (bipyramidBoundary b c).castSucc := by
  unfold IsNaming; decide +kernel

/-- The vertices of the boundary triangles of a tetrahedron. -/
def tetrahedronBoundary (k c : Fin 4) : Fin 5 :=
  if c = k then 3 else c.castSucc

/-- The vertices of a single tetrahedron. -/
theorem isNaming_tetrahedron :
    IsNaming tetrahedron (fun _ c => c.castSucc) tetrahedronBoundary := by
  unfold IsNaming; decide +kernel

/-- The four cones form the same tetrahedron, with the new vertex `4`. -/
theorem isNaming_cone :
    IsNaming coneTetrahedra (fun k c => if c = k then 4 else c.castSucc) tetrahedronBoundary := by
  unfold IsNaming; decide +kernel

/-! ### The moves in the boundary of the 4-simplex -/

/-- The members of one side of a Pachner move. -/
private theorem mem_ball {S s : Finset (Fin 5)} :
    s ∈ (DefectTQFT.simplexBoundaryBall 3 S).faces ↔ s.Nonempty ∧ ∃ i ∈ S, i ∉ s :=
  Iff.rfl

/-- The two tetrahedra are the facets of the 4-simplex opposite to the poles. -/
theorem exists_two_iff {s : Finset (Fin 5)} (hs : s.card = 4) :
    (∃ i, s = Finset.univ.image (twoVertices i)) ↔
      s ∈ (DefectTQFT.simplexBoundaryBall 3 {3, 4}).faces := by
  rw [mem_ball]
  revert s
  decide +kernel

/-- The three tetrahedra are the facets of the 4-simplex opposite to the vertices of the equator. -/
theorem exists_three_iff {s : Finset (Fin 5)} (hs : s.card = 4) :
    (∃ k, s = Finset.univ.image (threeVertices k)) ↔
      s ∈ (DefectTQFT.simplexBoundaryBall 3 {0, 1, 2}).faces := by
  rw [mem_ball]
  revert s
  decide +kernel

/-- The four cones are the facets of the 4-simplex through the new vertex. -/
theorem exists_cone_iff {s : Finset (Fin 5)} (hs : s.card = 4) :
    (∃ k : Fin 4, s = Finset.univ.image fun c : Fin 4 => if c = k then 4 else c.castSucc) ↔
      s ∈ (DefectTQFT.simplexBoundaryBall 3 {0, 1, 2, 3}).faces := by
  rw [mem_ball]
  revert s
  decide +kernel

/-! ### The 2-3 move of the library -/

section Move

variable {ρ : Type*} {K : TetrahedralGluing (ρ ⊕ Fin 2)} {L : TetrahedralGluing (ρ ⊕ Fin 3)}

/-- The gluing `K` contains the pattern `P`: glued faces of `P` are glued in the same way in `K`. -/
def Contains {τ β : Type*} (K : TetrahedralGluing (ρ ⊕ τ)) (P : GluingPattern τ β) : Prop :=
  ∀ f g, P.partner (.inl f) = .inl g → K.partner (.inr f.1, f.2) = (.inr g.1, g.2) ∧
    K.vertexMap (.inr f.1, f.2) = P.vertexMap (.inl f)

/-- A 2-3 move starts at a copy of the two tetrahedra. -/
theorem contains_two (h : TetrahedralGluing.IsMove23 K L) : Contains K twoBipyramid := by
  obtain ⟨h₁, h₂, -, -⟩ := h
  have h₃ : K.partner (.inr 1, 3) = (.inr 0, 3) := by rw [← h₁, K.partner_partner]
  have h₄ : K.vertexMap (.inr 1, 3) = 1 := by rw [← h₁, K.vertexMap_partner, h₂, inv_one]
  rintro ⟨i, k⟩ g hg
  obtain ⟨rfl, rfl⟩ : k = 3 ∧ g = (i.rev, 3) := by
    revert i k g
    decide +kernel
  fin_cases i
  · exact ⟨h₁, h₂.trans (by decide)⟩
  · exact ⟨h₃, h₄.trans (by decide)⟩

/-- A 2-3 move ends with a copy of the three tetrahedra. -/
theorem contains_three (h : TetrahedralGluing.IsMove23 K L) : Contains L threeBipyramid := by
  obtain ⟨-, -, h, -⟩ := h
  rintro ⟨k, l⟩ g hg
  obtain ⟨m, hm, rfl, rfl, hv⟩ : ∃ m : Fin 3, k ≠ m ∧ l = m.castSucc ∧ g = (m, k.castSucc) ∧
      threeBipyramid.vertexMap (.inl (k, l)) = Equiv.swap k.castSucc m.castSucc := by
    revert k l g
    decide +kernel
  exact ⟨(h k m hm).1, (h k m hm).2.trans hv.symm⟩

/-- The triangles outside a pattern `P` in a gluing that contains it: the faces of the other
tetrahedra, and the faces of `P` at the boundary triangles. -/
def outer {τ β : Type*} (P : GluingPattern τ β) : (ρ × Fin 4) ⊕ β → Option ((ρ ⊕ τ) × Fin 4) :=
  Sum.elim (fun f => some (.inl f.1, f.2)) fun b =>
    (P.partner (.inr b)).elim (fun f => some (.inr f.1, f.2)) fun _ => none

/-- The labels of the vertices of these triangles. -/
def outerLabel {τ β : Type*} (P : GluingPattern τ β) : (ρ × Fin 4) ⊕ β → Equiv.Perm (Fin 4) :=
  Sum.elim 1 fun b => P.vertexMap (.inr b)

/-- **The outside of the bipyramid.**  A 2-3 move keeps all other gluings, when the boundary
triangles of the two patterns are identified. -/
theorem outer_glued (h : TetrahedralGluing.IsMove23 K L) {x y : (ρ × Fin 4) ⊕ (Fin 2 × Fin 3)}
    {f f' : (ρ ⊕ Fin 2) × Fin 4} {g g' : (ρ ⊕ Fin 3) × Fin 4} (hf : outer twoBipyramid x = some f)
    (hf' : outer twoBipyramid y = some f') (hg : outer threeBipyramid x = some g)
    (hg' : outer threeBipyramid y = some g') (hK : K.partner f = f') : L.partner g = g' ∧
      (outerLabel threeBipyramid y)⁻¹ * L.vertexMap g * outerLabel threeBipyramid x =
        (outerLabel twoBipyramid y)⁻¹ * K.vertexMap f * outerLabel twoBipyramid x := by
  have label : ∀ (i : Fin 2) (k : Fin 3), k.castSucc ≠ 3 ∧
      (if i = 0 then 1 else Equiv.swap k.castSucc 3) =
        threeBipyramid.vertexMap (.inr (i, k)) * (twoBipyramid.vertexMap (.inr (i, k)))⁻¹ := by
    decide +kernel
  -- the old face at a triangle, and the new one
  have key (x : (ρ × Fin 4) ⊕ (Fin 2 × Fin 3)) {f g} (hf : outer twoBipyramid x = some f)
      (hg : outer threeBipyramid x = some g) : (f.1.isRight → f.2 ≠ 3) ∧
        TetrahedralGluing.move23Face f =
          (g, outerLabel threeBipyramid x * (outerLabel twoBipyramid x)⁻¹) := by
    rcases x with x | ⟨i, k⟩ <;> obtain rfl := Option.some_injective _ hf <;>
      obtain rfl := Option.some_injective _ hg
    · exact ⟨nofun, rfl⟩
    · refine ⟨fun _ => (label i k).1, ?_⟩
      fin_cases i <;> fin_cases k
      exacts [Prod.ext rfl (label 0 0).2, Prod.ext rfl (label 0 1).2, Prod.ext rfl (label 0 2).2,
        Prod.ext rfl (label 1 0).2, Prod.ext rfl (label 1 1).2, Prod.ext rfl (label 1 2).2]
  obtain ⟨h₁, h₂⟩ := key x hf hg
  have h₃ := h.2.2.2 f h₁
  rw [hK, h₂, (key y hf' hg').2] at h₃
  refine ⟨h₃.1, ?_⟩
  rw [h₃.2]
  group

end Move

end Published2.GluingPattern.StellarSanity
