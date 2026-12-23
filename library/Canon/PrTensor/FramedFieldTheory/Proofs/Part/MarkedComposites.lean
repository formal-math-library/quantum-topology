/-
Composites in marked triangles.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Composites
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.SimplexChain

/-!
# Composites in marked triangles

In a marked triangle the pointing of the long side is the composite of the pointings of the short
sides, moved along the triangle. A cell between two marked triangles carries on the long sides
the horizontal composite of its values on the short sides, for these identifications.

## Main results

* `BraidedDualizability.FFT.PointedSimplex.exists_composite_pointing`: the long side.
* `BraidedDualizability.FFT.PointedSimplex.exists_composite_pointings`: cells between triangles.
-/

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT.PointedSimplex

open Reading

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {a b₀ b₁ b₂ : MarkedBicat h} {p : a ⟶ b₀} {q : a ⟶ b₁} {r : a ⟶ b₂}

/-- The object of a vertex is the end of its point. -/
theorem mark_eq_of_point (P : PointedSimplex h 2) {i : Fin 3} {b : MarkedBicat h} {x : a ⟶ b}
    (hx : x.edge = P.point i) : (⟨markAt σ P.simplex i⟩ : MarkedBicat h) = b :=
  congrArg MarkedBicat.mk ((P.point_end i).symm.trans
    ((congrArg (fun t => markOf σ (endOf t)) hx.symm).trans x.end_eq))

/-- The base is the start of a point. -/
theorem base_eq_of_point (P : PointedSimplex h 2) {i : Fin 3} {b : MarkedBicat h} {x : a ⟶ b}
    (hx : x.edge = P.point i) : (⟨P.base⟩ : MarkedBicat h) = a :=
  congrArg MarkedBicat.mk ((P.point_start i).symm.trans
    ((congrArg (fun t => markOf σ (startOf t)) hx.symm).trans x.start_eq))

/-- Points, sides and pointings named by their edges and arrows are those of the simplex. -/
theorem exists_chain_eq (P : PointedSimplex h 2) (y : P.chain.Marking) {f : b₀ ⟶ b₁}
    {g : b₁ ⟶ b₂}
    (hp : p.edge = P.point 0) (hq : q.edge = P.point 1) (hr : r.edge = P.point 2)
    (hf : f.edge = edgeOf W P.simplex 0 1) (hg : g.edge = edgeOf W P.simplex 1 2)
    {π : q ⟶ p ≫ f} {ρ : r ⟶ q ≫ g}
    (hπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (hρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide))) :
    ∃ (f₁ : b₀ ⟶ b₂) (c : f ≫ g ≅ f₁), f₁.edge = edgeOf W P.simplex 0 2 ∧
      HoPoint.arrow (ρ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom) =
          HoPoint.arrow (y.pointing 0 2 (by decide)) ∧
      ∀ (α : h.isPinned.Cell (edgeOf W P.simplex 0 1) f.edge)
        (β : h.isPinned.Cell (edgeOf W P.simplex 1 2) g.edge),
        HoPoint.arrow α =
            HoPoint.arrow (𝟙 (⟨edgeOf W P.simplex 0 1⟩ : HoPoint (h.isPinned.segal 1))) →
        HoPoint.arrow β =
            HoPoint.arrow (𝟙 (⟨edgeOf W P.simplex 1 2⟩ : HoPoint (h.isPinned.segal 1))) →
        HoPoint.arrow
            (bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α β) =
          HoPoint.arrow c.inv := by
  obtain rfl := base_eq_of_point P hp
  obtain rfl := mark_eq_of_point P hp
  obtain rfl := mark_eq_of_point P hq
  obtain rfl := mark_eq_of_point P hr
  obtain rfl : p = P.chain.point 0 := markedArr_ext hp
  obtain rfl : q = P.chain.point 1 := markedArr_ext hq
  obtain rfl : r = P.chain.point 2 := markedArr_ext hr
  obtain rfl : f = P.chain.arr 0 1 (by decide) := markedArr_ext hf
  obtain rfl : g = P.chain.arr 1 2 (by decide) := markedArr_ext hg
  obtain rfl : π = y.pointing 0 1 (by decide) := HoPoint.arrow_injective hπ
  obtain rfl : ρ = y.pointing 1 2 (by decide) := HoPoint.arrow_injective hρ
  let c := P.chain.comp 0 1 2 (by decide) (by decide)
  refine ⟨P.chain.arr 0 2 (by decide), isoOfCell c, rfl, ?_, fun α β hα hβ => ?_⟩
  · rw [y.pointing_comp 0 1 2 (by decide) (by decide)]
    refine congrArg HoPoint.arrow ?_
    simp only [moveTo, compPointing, Category.assoc]
    rfl
  · obtain rfl : α = 𝟙 _ := HoPoint.arrow_injective hα
    obtain rfl : β = 𝟙 _ := HoPoint.arrow_injective hβ
    rfl

/-- The pointing of the long side of a marked triangle is a composite pointing. -/
theorem exists_composite_pointing (P : PointedSimplex h 2) (y : P.chain.Marking)
    {f : b₀ ⟶ b₁} {g : b₁ ⟶ b₂}
    (hp : p.edge = P.point 0) (hq : q.edge = P.point 1) (hr : r.edge = P.point 2)
    (hf : f.edge = edgeOf W P.simplex 0 1) (hg : g.edge = edgeOf W P.simplex 1 2)
    {π : q ⟶ p ≫ f} {ρ : r ⟶ q ≫ g}
    (hπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (hρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide))) :
    ∃ (f₁ : b₀ ⟶ b₂) (c : f ≫ g ≅ f₁), f₁.edge = edgeOf W P.simplex 0 2 ∧
      HoPoint.arrow (ρ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom) =
          HoPoint.arrow (y.pointing 0 2 (by decide)) := by
  obtain ⟨f₁, c, h₁, h₂, -⟩ := exists_chain_eq P y hp hq hr hf hg hπ hρ
  exact ⟨f₁, c, h₁, h₂⟩

/-- Identifications of the ends do not change the arrow. -/
theorem arrow_eqToHom_conj {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {x x' z z' : HoPoint hZ} (e : x = x') (t : x' ⟶ z') (e' : z' = z) :
    HoPoint.arrow (eqToHom e ≫ t ≫ eqToHom e') = HoPoint.arrow t := by
  subst e e'
  simp

/-- An intertwining relation up to the names of the ends, solved for the middle. -/
theorem inv_comp_hom_eq {D : Type*} [Category D] {X₀ X Y₀ Y M N : D} (e : X₀ = X) (e' : Y₀ = Y)
    {i : X ⟶ M} {w : M ⟶ N} {F : X₀ ⟶ Y₀} {j : Y ⟶ N} {d : N ⟶ Y} (hd : j ≫ d = 𝟙 Y)
    (key : (eqToHom e ≫ i) ≫ w = F ≫ eqToHom e' ≫ j) :
    i ≫ w ≫ d = eqToHom e.symm ≫ F ≫ eqToHom e' := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key ⊢
  rw [← Category.assoc, key, Category.assoc, hd, Category.comp_id]

/-- **A cell between two marked triangles carries on the long sides the horizontal composite of
its values on the short sides**, for the identifications moving the composite pointings to those
of the long sides. -/
theorem exists_composite_pointings {G : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌} (P P' : PointedSimplex h 2)
    (y : P.chain.Marking) (y' : P'.chain.Marking) (hP : P.simplex = edgeSource (W _⦋2⦌) G)
    (hP' : P'.simplex = edgeTarget (W _⦋2⦌) G) (hPP : ∀ i, P'.point i = P.point i)
    {f f' : b₀ ⟶ b₁} {g g' : b₁ ⟶ b₂} {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (hp : p.edge = P.point 0) (hq : q.edge = P.point 1) (hr : r.edge = P.point 2)
    (hφ : HoPoint.arrow φ = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G))
    (hψ : HoPoint.arrow ψ = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G))
    {π : q ⟶ p ≫ f} {π' : q ⟶ p ≫ f'} {ρ : r ⟶ q ≫ g} {ρ' : r ⟶ q ≫ g'}
    (hπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (hπ' : HoPoint.arrow π' = HoPoint.arrow (y'.pointing 0 1 (by decide)))
    (hρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide)))
    (hρ' : HoPoint.arrow ρ' = HoPoint.arrow (y'.pointing 1 2 (by decide))) :
    ∃ (f₁ f₂ : b₀ ⟶ b₂) (ν : f₁ ⟶ f₂) (c : f ≫ g ≅ f₁) (c' : f' ≫ g' ≅ f₂),
      HoPoint.arrow ν = HoArrow.ofEdge
          (((W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G) ∧
        (φ ▷ g ≫ f' ◁ ψ) ≫ c'.hom = c.hom ≫ ν ∧
        HoPoint.arrow (ρ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom) =
            HoPoint.arrow (y.pointing 0 2 (by decide)) ∧
        HoPoint.arrow (ρ' ≫ π' ▷ g' ≫ (α_ p f' g').hom ≫ p ◁ c'.hom) =
            HoPoint.arrow (y'.pointing 0 2 (by decide)) := by
  obtain ⟨Θ, hΘ⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge G)
    (p := ⟨P.simplex⟩) (q := ⟨P'.simplex⟩) hP.symm hP'.symm
  let ω := P.simplex
  let ω' := P'.simplex
  have hface : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {x z : levelPoint W 1} (hx : levelMap θ ω = x)
      (hz : levelMap θ ω' = z), HoPoint.arrow (h.isPinned.face θ hx hz Θ) =
        HoArrow.ofEdge (((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) G) := fun θ x z hx hz => by
    rw [IsPinned.arrow_face, hΘ, HoArrow.map_ofEdge]
  have ef := hφ.trans (hface _ (levelMap_δ_two_self ω) (levelMap_δ_two_self ω')).symm
  have eg := hψ.trans (hface _ (levelMap_δ_zero_self ω) (levelMap_δ_zero_self ω')).symm
  have hf : f.edge = edgeOf W ω 0 1 := congrArg HoArrow.src ef
  have hf' : f'.edge = edgeOf W ω' 0 1 := congrArg HoArrow.tgt ef
  have hg : g.edge = edgeOf W ω 1 2 := congrArg HoArrow.src eg
  have hg' : g'.edge = edgeOf W ω' 1 2 := congrArg HoArrow.tgt eg
  obtain ⟨f₁, c, hf₁, hc, hb⟩ := exists_chain_eq P y hp hq hr hf hg hπ hρ
  obtain ⟨f₂, c', hf₂, hc', hb'⟩ := exists_chain_eq P' y' (hp.trans (hPP 0).symm)
    (hq.trans (hPP 1).symm) (hr.trans (hPP 2).symm) hf' hg' hπ' hρ'
  let ν : h.isPinned.Cell f₁.edge f₂.edge := eqToHom (congrArg HoPoint.mk hf₁) ≫
    h.isPinned.face _ (levelMap_δ_one_self ω) (levelMap_δ_one_self ω') Θ ≫
      eqToHom (congrArg HoPoint.mk hf₂.symm)
  let α : h.isPinned.Cell (edgeOf W ω 0 1) f.edge := eqToHom (congrArg HoPoint.mk hf.symm)
  let α' : h.isPinned.Cell (edgeOf W ω' 0 1) f'.edge := eqToHom (congrArg HoPoint.mk hf'.symm)
  let β : h.isPinned.Cell (edgeOf W ω 1 2) g.edge := eqToHom (congrArg HoPoint.mk hg.symm)
  let β' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge := eqToHom (congrArg HoPoint.mk hg'.symm)
  have key := bracket_whisker_eq_face_two (h := h) Θ
    (comp_eqToHom_of_arrow (congrArg HoPoint.mk hf.symm) (congrArg HoPoint.mk hf'.symm) _ φ
      ef.symm : _ ≫ α' = α ≫ φ)
    (comp_eqToHom_of_arrow (congrArg HoPoint.mk hg.symm) (congrArg HoPoint.mk hg'.symm) _ ψ
      eg.symm : _ ≫ β' = β ≫ ψ)
  have hid : ∀ {x z : levelPoint W 1} (e : x = z), HoPoint.arrow
      (eqToHom (congrArg HoPoint.mk e) : h.isPinned.Cell x z) =
        HoPoint.arrow (𝟙 (⟨x⟩ : HoPoint (h.isPinned.segal 1))) := by
    rintro x _ rfl
    rfl
  have bb := hb α β (hid hf.symm) (hid hg.symm)
  have bb' := hb' α' β' (hid hf'.symm) (hid hg'.symm)
  have e₁ : bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α β =
      eqToHom (congrArg HoPoint.mk hf₁.symm) ≫ c.inv :=
    HoPoint.arrow_injective (bb.trans (arrow_eqToHom_comp _ _).symm)
  have e₂ : bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α' β' =
      eqToHom (congrArg HoPoint.mk hf₂.symm) ≫ c'.inv :=
    HoPoint.arrow_injective (bb'.trans (arrow_eqToHom_comp _ _).symm)
  have hν : HoPoint.arrow ν = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G) :=
    (arrow_eqToHom_conj _ _ _).trans
      (hface _ (levelMap_δ_one_self ω) (levelMap_δ_one_self ω'))
  refine ⟨f₁, f₂, (ν : f₁ ⟶ f₂), c, c', hν, (Iso.inv_comp_eq c).1 ?_, hc, hc'⟩
  rw [e₁, e₂] at key
  exact inv_comp_hom_eq (congrArg HoPoint.mk hf₁.symm) (congrArg HoPoint.mk hf₂.symm) c'.inv_hom_id
    key

end BraidedDualizability.FFT.PointedSimplex

end
