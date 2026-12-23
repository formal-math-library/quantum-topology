/-
The glued trees of pants read in the row of their four discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionTreeValues
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RowReading
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TwiceJoined

/-!
# The glued trees in the row of their discs

Pants with an annulus and pants put in at their legs have a spine joined from those of the parts.
A map which reads the tree values along this spine in the row of the four discs reads the glued
vectors as the composites of the values of the parts.

## Main definitions

* `rowLegs`: the row of the colours of four discs, carried to other objects.

## Main results

* `leftTree_row`, `rightTree_row`: **the trees in the row of their discs.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces
open PreAbstractSimplicialComplex Function
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The row of the colours of four discs, carried along morphisms of these colours. -/
def rowLegs {ι : Type} {Z : ι → Center C} {i₀ i₁ i₂ i₃ : ι} {W₀ W₁ W₂ W₃ : DrinfeldCenter C}
    (p₀ : (Z i₀ : DrinfeldCenter C) ⟶ W₀) (p₁ : (Z i₁ : DrinfeldCenter C) ⟶ W₁)
    (p₂ : (Z i₂ : DrinfeldCenter C) ⟶ W₂) (p₃ : (Z i₃ : DrinfeldCenter C) ⟶ W₃) :
    (listObj id ([i₀, i₁, i₂, i₃].map fun i =>
      treeColour (leftDualColours (fun i => some (Z i)) i)) : DrinfeldCenter C) ⟶
      W₀ ⊗ (W₁ ⊗ (W₂ ⊗ W₃)) :=
  ((leafColourIso (Z i₀ : DrinfeldCenter C)).hom ≫ p₀) ⊗ₘ
    (((leafColourIso (Z i₁ : DrinfeldCenter C)).hom ≫ p₁) ⊗ₘ
      (((leafColourIso (Z i₂ : DrinfeldCenter C)).hom ≫ p₂) ⊗ₘ
        ((ρ_ _).hom ≫ (leafColourIso (Z i₃ : DrinfeldCenter C)).hom ≫ p₃)))

variable {r : {r : TensorCat.SimpleClass C → k //
    ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {n na nb n₃ nW N : ℕ} {J ι ιa ιb ι₃ ιW : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {KW : PreAbstractSimplicialComplex (Fin nW)} {PW : Set (Fin 3 → Fin nW)} {vW : ιW → Fin nW}
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {W : DiscClosure KW PW vW} {Ua : DiscClosure Ka Pa va} {Ub : DiscClosure Kb Pb vb}
  {U₃ : DiscClosure K₃ P₃ v₃} {a : Fin na → Fin nW} {b : Fin nb → Fin nW}
  {iW : Fin nW → Fin n} {i₃ : Fin n₃ → Fin n} {pa : ιa → ιW} {pb : ιb → ιW}
  {jW : ιW → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₃ : ι₃ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C}
  {π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C)}
  {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge} {Γ₃ : Set K₃.OrdEdge} {Γ : Set K.OrdEdge}

open Classical in
/-- **The tree with the inner pants on the left in the row of its discs.** -/
theorem leftTree_row [Fintype ι] [Fintype ιa] [Fintype ιb] [Fintype ι₃]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB)
    {y x x₀ L R : DrinfeldCenter C} {cU₃ cL₃ cR₃ : ι₃} {cUa cLa : ιa} {cUb cLb cRb : ιb}
    (haA : jW (pa cUa) = rimDisc jA true) (hbB : jW (pb cUb) = rimDisc jB true)
    (hcA : j₃ cR₃ = rimDisc jA false) (hcB : j₃ cL₃ = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃)
    (Ha : IsHangingCircle Ua.toMap Γa (Sum.inr cUa) (va cUa))
    (Hb : IsHangingCircle Ub.toMap Γb (Sum.inr cUb) (vb cUb))
    (HA : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cR₃) (v₃ cR₃))
    (HB : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cL₃) (v₃ cL₃))
    (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    {uU uL uR uI : ι} (huU : j₃ cU₃ = Sum.inl uU) (huL : jW (pb cLb) = Sum.inl uL)
    (huR : jW (pb cRb) = Sum.inl uR) (huI : jW (pa cLa) = Sum.inl uI)
    {a₃ : (Y (j₃ cU₃) : DrinfeldCenter C) ≅ y}
    {b₃ : (Y (j₃ cL₃) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {c₃ : (Y (j₃ cR₃) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {N₃ : ℕ} {Q₃ : Fin 5 → Fin (N₃ + 1) → K₃.Dart} (hN₃ : N₃ ≠ 0)
    {Φ₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((xᘁ : DrinfeldCenter C) ⊗ (x₀ᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w U₃ (Y ∘ j₃) Γ₃ Q₃ cU₃ cL₃ cR₃ a₃ b₃ c₃ Φ₃)
    {aa : (Y (jW (pa cUa)) : DrinfeldCenter C) ≅ x₀}
    {qa : (Y (jW (pa cLa)) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Qa : Fin 3 → List Ka.Dart}
    {xa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r)} {c₀ : k}
    (hxa : IsAnnulusValue r w Ua (Y ∘ jW ∘ pa) Γa cUa cLa aa qa Qa xa c₀)
    {ab : (Y (jW (pb cUb)) : DrinfeldCenter C) ≅ x} {bb : (Y (jW (pb cLb)) : DrinfeldCenter C) ≅ L}
    {cb : (Y (jW (pb cRb)) : DrinfeldCenter C) ≅ R} {Nb : ℕ}
    {Qb : Fin 5 → Fin (Nb + 1) → Kb.Dart}
    {Φb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L ⊗ R))}
    (hΦb : IsPantsValue r w Ub (Y ∘ jW ∘ pb) Γb Qb cUb cLb cRb ab bb cb Φb)
    (hπA : castPairing (congrArg Y haA) (congrArg Y hcA) (π jA) =
      (show Y (j₃ cR₃) ⊗ Y (jW (pa cUa)) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    (hπB : castPairing (congrArg Y hbB) (congrArg Y hcB) (π jB) =
      (show Y (j₃ cL₃) ⊗ Y (jW (pb cUb)) ⟶ 𝟙_ (Center C) from
        (b₃.hom ⊗ₘ ab.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C)))
    -- the spine and a band along it
    (f₃ : IsTurnPart T U₃ i₃) (fa : IsTurnPart T Ua (iW ∘ a)) (fb : IsTurnPart T Ub (iW ∘ b))
    (hΓ : IsTwiceJoined T Γ Ua Γa cUa (iW ∘ a) Ub Γb cUb (iW ∘ b) U₃ Γ₃ cR₃ cL₃ i₃)
    {Rm : Type} [Finite Rm] {S : BandShape C Rm ι} {j : Rm → K.Dart}
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base)
    {pair : Rm → Rm} {b₀ : Rm} {Tr : TreeShape} {arcs segs : List (List Rm)}
    (hR : IsSubdividedRim S pair b₀ Tr arcs [uU, uL, uR, uI] segs)
    (hp : ∀ b, pair b ≠ b → T.toMap.flip (j b) = j (pair b))
    (hb₀ : (j b₀).1 = Prod.map i₃ i₃ (Q₃ 4 0).1)
    (e₀ : S.colour uU = Y (j₃ cU₃)) (e₁ : S.colour uL = Y (jW (pb cLb)))
    (e₂ : S.colour uR = Y (jW (pb cRb))) (e₃ : S.colour uI = Y (jW (pa cLa)))
    (x₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r))
    (xb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r)) {V : T.space k (Y ∘ Sum.inl)}
    (hV : V = hI.insertion k r hmk T U sh o hsh Y π
      (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa.1 ⊗ₜ xb.1) ⊗ₜ x₃.1))) :
    let z : ι → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let cs : List ι := [uU, uL, uR, uI]
    ∀ (ψ : 𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs.map z)),
      (∀ (T₁ : TreeShape) (s t : Rm → Rm) (d : Rm → ι) (q : List Rm),
        (∀ b ∈ q, pair (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q)
          b₀ T₁ s t d →
        ∀ (f : 𝟙_ C ⟶ (T₁.block s (fun b => z (d b)) b₀).1)
          (e : (T₁.leaves s b₀).map (fun b => z (d b)) = cs.map z),
        IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q) T₁
          (fun g θ => h.bandFunctional hs g θ r.1 w V)
          (T₁.block s (fun b => z (d b)) b₀) f →
        (DrinfeldCenter.forget C).map ψ =
          f ≫ ((TreeShape.flatIso s (fun b => z (d b)) T₁ b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f) →
      ψ ≫ rowLegs (eqToHom e₀ ≫ a₃.hom) (eqToHom e₁ ≫ bb.hom) (eqToHom e₂ ≫ cb.hom)
          (eqToHom e₃ ≫ qa.hom) =
        ((w ^ (N₃ + ((Qa 1).length - 1)) *
            PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
          (w ^ (N₃ + Nb) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
          c₀) •
          (Φ₃ x₃ ≫ y ◁ (Pieces.bendEquiv k x (L ⊗ R) (Φb xb) ▷ (x₀ᘁ : DrinfeldCenter C) ≫
            (α_ L R (x₀ᘁ : DrinfeldCenter C)).hom)) := by
  subst hV
  intro z cs ψ hψ
  obtain ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, Γ', hJ₁, hJ, hm, hside, hface, hread⟩ :=
    exists_value_insertion_leftTree hI hmk T U sh o hsh hdim hr hw hU hW hne hall haA hbB hcA hcB
      hrim Ha Hb HA HB hfa hfb hf₃ hsa hsb hs₃ huU huL huR huI hN₃ hΦ₃ hxa hΦb hπA hπB
  obtain rfl : Γ = Γ' := hΓ.unique
    ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, hJ₁, hJ, hm, hside, hface⟩ f₃ fa fb
  obtain ⟨pair', b₀', arcs', segs', Ps, cs', σ, p, d, sgn, i₀', i₁', i₂', i₃', e₀', e₁', e₂', e₃',
    hz, hb₀', hR', hPs, hS, hsgn, hl, hcs', hdisc, hflip, hval⟩ := hread h hs
  obtain rfl : cs' = cs := List.map_injective_iff.2 Sum.inr_injective hdisc
  simp only [cs, List.cons.injEq, and_true] at hcs'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs'
  obtain rfl : b₀' = b₀ := h.cutRim.injective (Subtype.ext (hb₀'.trans hb₀.symm))
  obtain ⟨G, hG, hG'⟩ := hval x₃ xb
  have : Nonempty ι := ⟨uU⟩
  have hψG := hG.rowValue_eq hR' hR h.cutRim.injective hflip hp hPs hS hsgn hl ψ hψ G hz
  refine (congrArg (· ≫ rowLegs _ _ _ _) hψG).trans ?_
  exact (Category.assoc (obj := DrinfeldCenter C) _ _ _).trans hG'

open Classical in
/-- **The tree with the inner pants on the right in the row of its discs.** -/
theorem rightTree_row [Finite ι] [Fintype ιa] [Fintype ιb] [Fintype ι₃]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB)
    {y x x₀ L R : DrinfeldCenter C} {cU₃ cL₃ cR₃ : ι₃} {cUa cLa cRa : ιa} {cUb cLb : ιb}
    (haA : jW (pa cUa) = rimDisc jA true) (hbB : jW (pb cUb) = rimDisc jB true)
    (hcA : j₃ cR₃ = rimDisc jA false) (hcB : j₃ cL₃ = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃)
    (Ha : IsHangingCircle Ua.toMap Γa (Sum.inr cUa) (va cUa))
    (Hb : IsHangingCircle Ub.toMap Γb (Sum.inr cUb) (vb cUb))
    (HA : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cR₃) (v₃ cR₃))
    (HB : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cL₃) (v₃ cL₃))
    (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    {uU uI uL uR : ι} (huU : j₃ cU₃ = Sum.inl uU) (huI : jW (pb cLb) = Sum.inl uI)
    (huL : jW (pa cLa) = Sum.inl uL) (huR : jW (pa cRa) = Sum.inl uR)
    {a₃ : (Y (j₃ cU₃) : DrinfeldCenter C) ≅ y}
    {b₃ : (Y (j₃ cL₃) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {c₃ : (Y (j₃ cR₃) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {N₃ : ℕ} {Q₃ : Fin 5 → Fin (N₃ + 1) → K₃.Dart} (hN₃ : N₃ ≠ 0)
    {Φ₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((x₀ᘁ : DrinfeldCenter C) ⊗ (xᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w U₃ (Y ∘ j₃) Γ₃ Q₃ cU₃ cL₃ cR₃ a₃ b₃ c₃ Φ₃)
    {aa : (Y (jW (pa cUa)) : DrinfeldCenter C) ≅ x} {ba : (Y (jW (pa cLa)) : DrinfeldCenter C) ≅ L}
    {ca : (Y (jW (pa cRa)) : DrinfeldCenter C) ≅ R} {Na : ℕ}
    {Qa : Fin 5 → Fin (Na + 1) → Ka.Dart}
    {Φa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L ⊗ R))}
    (hΦa : IsPantsValue r w Ua (Y ∘ jW ∘ pa) Γa Qa cUa cLa cRa aa ba ca Φa)
    {ab : (Y (jW (pb cUb)) : DrinfeldCenter C) ≅ x₀}
    {qb : (Y (jW (pb cLb)) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Qb : Fin 3 → List Kb.Dart}
    {xb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r)} {c₀ : k}
    (hxb : IsAnnulusValue r w Ub (Y ∘ jW ∘ pb) Γb cUb cLb ab qb Qb xb c₀)
    (hπA : castPairing (congrArg Y haA) (congrArg Y hcA) (π jA) =
      (show Y (j₃ cR₃) ⊗ Y (jW (pa cUa)) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C)))
    (hπB : castPairing (congrArg Y hbB) (congrArg Y hcB) (π jB) =
      (show Y (j₃ cL₃) ⊗ Y (jW (pb cUb)) ⟶ 𝟙_ (Center C) from
        (b₃.hom ⊗ₘ ab.hom) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    -- the spine and a band along it
    (f₃ : IsTurnPart T U₃ i₃) (fa : IsTurnPart T Ua (iW ∘ a)) (fb : IsTurnPart T Ub (iW ∘ b))
    (hΓ : IsTwiceJoined T Γ Ua Γa cUa (iW ∘ a) Ub Γb cUb (iW ∘ b) U₃ Γ₃ cR₃ cL₃ i₃)
    {Rm κ : Type} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {j : Rm → K.Dart} {disc : κ → ι}
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ j
      fun i => Sum.inr (disc i))
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base)
    {pair : Rm → Rm} {b₀ : Rm} {Tr : TreeShape} {arcs segs : List (List Rm)} {l₀ l₁ l₂ l₃ : κ}
    (hR : IsSubdividedRim S pair b₀ Tr arcs [l₀, l₁, l₂, l₃] segs)
    (hd : [l₀, l₁, l₂, l₃].map disc = [uU, uI, uL, uR])
    (hp : ∀ b, pair b ≠ b → T.toMap.flip (j b) = j (pair b))
    (hb₀ : (j b₀).1 = Prod.map i₃ i₃ (Q₃ 4 0).1)
    (e₀ : S.colour l₀ = Y (j₃ cU₃)) (e₁ : S.colour l₁ = Y (jW (pb cLb)))
    (e₂ : S.colour l₂ = Y (jW (pa cLa))) (e₃ : S.colour l₃ = Y (jW (pa cRa)))
    (x₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r))
    (xa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r)) {V : T.space k (Y ∘ Sum.inl)}
    (hV : V = hI.insertion k r hmk T U sh o hsh Y π
      (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa.1 ⊗ₜ xb.1) ⊗ₜ x₃.1))) :
    let z : κ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let cs : List κ := [l₀, l₁, l₂, l₃]
    ∀ (ψ : 𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs.map z)),
      (∀ (T₁ : TreeShape) (s t : Rm → Rm) (d : Rm → κ) (q : List Rm),
        (∀ b ∈ q, pair (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q)
          b₀ T₁ s t d →
        ∀ (f : 𝟙_ C ⟶ (T₁.block s (fun b => z (d b)) b₀).1)
          (e : (T₁.leaves s b₀).map (fun b => z (d b)) = cs.map z),
        IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ q) T₁
          (fun g θ => h.bandFunctional hs g θ r.1 w V)
          (T₁.block s (fun b => z (d b)) b₀) f →
        (DrinfeldCenter.forget C).map ψ =
          f ≫ ((TreeShape.flatIso s (fun b => z (d b)) T₁ b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f) →
      ψ ≫ rowLegs (eqToHom e₀ ≫ a₃.hom) (eqToHom e₁ ≫ qb.hom) (eqToHom e₂ ≫ ba.hom)
          (eqToHom e₃ ≫ ca.hom) =
        ((w ^ (N₃ + Na) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
          (w ^ (N₃ + ((Qb 1).length - 1)) *
            PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
          (Φ₃ x₃ ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁ Pieces.bendEquiv k x (L ⊗ R) (Φa xa))) := by
  subst hV
  intro z cs ψ hψ
  obtain ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, Γ', hJ₁, hJ, hm, hside, hface, hread⟩ :=
    exists_value_insertion_rightTree hI hmk T U sh o hsh hdim hr hw hU hW hne hall haA hbB hcA hcB
      hrim Ha Hb HA HB hfa hfb hf₃ hsa hsb hs₃ huU huI huL huR hN₃ hΦ₃ hΦa hxb hπA hπB
  obtain rfl : Γ = Γ' := hΓ.unique
    ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, hJ₁, hJ, hm, hside, hface⟩ f₃ fa fb
  obtain ⟨pair', b₀', arcs', segs', Ps, cs', σ, p, d, sgn, i₀', i₁', i₂', i₃', e₀', e₁', e₂', e₃',
    hz, hb₀', hR', hPs, hS, hsgn, hl, hcs', hdisc, hflip, hval⟩ := hread h hs
  have hcs : cs'.map (fun i => Sum.inr (disc i)) = cs.map fun i => Sum.inr (disc i) :=
    hdisc.trans ((congrArg (List.map Sum.inr) hd.symm).trans (List.map_map ..))
  obtain rfl : cs' = cs := List.map_injective_iff.2 h.disc_injective hcs
  simp only [cs, List.cons.injEq, and_true] at hcs'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs'
  obtain rfl : b₀' = b₀ := h.cutRim.injective (Subtype.ext (hb₀'.trans hb₀.symm))
  obtain ⟨G, hG, hG'⟩ := hval x₃ xa
  have : Nonempty κ := ⟨l₀⟩
  have hψG := hG.rowValue_eq hR' hR h.cutRim.injective hflip hp hPs hS hsgn hl ψ hψ G hz
  refine (congrArg (· ≫ rowLegs _ _ _ _) hψG).trans ?_
  exact (Category.assoc (obj := DrinfeldCenter C) _ _ _).trans hG'

end ShortProofs.TuraevViroExtended

end
