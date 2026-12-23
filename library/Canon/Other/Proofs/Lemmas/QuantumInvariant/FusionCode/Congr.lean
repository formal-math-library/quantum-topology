import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Term
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Exists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.StateEquiv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm
import Canon.Other.Proofs.Lemmas.StateSum.ContractionCongr

/-!
# Corresponding codes have the same coloured terms

When a bijection of crossings and one of segments, some of them reversed, carry the sides of one
code to those of another up to starting points, the blocks and the pairings correspond, so the
terms at isomorphic colours are equal.

## Main definitions

* `Canon.CrossingCode.crossWord`: the ends on one side named by their crossings.

## Main results

* `Canon.CrossingCode.sidePairing_eq`: the pairing of the sides in those names;
* `Canon.CrossingCode.colouredTerm_congr`: the terms of corresponding codes are equal.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open StringNet (EndsIso)
open TuraevViro (reverseEnds)

namespace CrossingCode

variable {g g' n : ℕ} {c : CrossingCode g g' n} {F : Fin n → C}

/-- The end at a crossing on one side, named by the crossing. -/
def crossEnd (c : CrossingCode g g' n) (left : Bool) (p : Fin n) : TangleEnd (Fin n) :=
  (p, left == c.isPositive p)

/-- The ends on one side of a lower circle named by their crossings. -/
def crossWord (c : CrossingCode g g' n) (j : Fin g') (left : Bool) : List (TangleEnd (Fin n)) :=
  (bif left then (c.lower j).reverse else c.lower j).map (c.crossEnd left)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- Named by crossings, the left is the reversed word of the right. -/
theorem reverseEnds_crossWord (c : CrossingCode g g' n) (j : Fin g') :
    reverseEnds (c.crossWord j false) = c.crossWord j true := by
  rw [TuraevViro.reverseEnds_eq, crossWord, crossWord, cond_true, cond_false, List.map_map,
    ← List.map_reverse]
  refine List.map_congr_left fun p _ => ?_
  cases hp : c.isPositive p <;> simp [crossEnd, TangleEnd.flip, hp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- Named by crossings, the ends of the two sides of a lower circle are distinct. -/
theorem IsSimple.nodup_crossWord (h : c.IsSimple) (j : Fin g') :
    (c.crossWord j true ++ c.crossWord j false).Nodup := by
  have hinj : ∀ left, Function.Injective (c.crossEnd left) := fun left a b e =>
    congrArg Prod.fst e
  rw [crossWord, crossWord, cond_true, cond_false, List.nodup_append]
  refine ⟨(List.nodup_reverse.2 (h.nodup_lower j)).map (hinj _),
    (h.nodup_lower j).map (hinj _), ?_⟩
  intro a ha b hb e
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
  obtain rfl : p = q := congrArg Prod.fst e
  cases hp : c.isPositive p <;> simp [crossEnd, hp] at e

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The colour at a side end is that of its crossing. -/
theorem colour_sideEnd (hF : ∀ p, F (c.nextUpper p) = F p) (left : Bool) (p : Fin n) :
    F (c.sideEnd left p).1 = F p ∧ (c.sideEnd left p).2 = (left == c.isPositive p) := by
  cases hb : (left == c.isPositive p)
  · refine ⟨?_, by simp [sideEnd, hb]⟩
    simp only [sideEnd, hb, cond_false]
    rw [← hF (c.nextUpper.symm p), Equiv.apply_symm_apply]
  · simp [sideEnd, hb]

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Named by segments or by crossings, the ends of a side stand for the same objects. -/
theorem endsObject_crossWord (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g') (left : Bool) :
    endsObject F (c.crossWord j left) = endsObject F (c.sideWord j left) := by
  refine tensorList_congr ?_
  simp only [crossWord, sideWord, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨h₁, h₂⟩ := colour_sideEnd hF left p
  simp only [Function.comp_apply, crossEnd, endObject, h₁, h₂]

/-- The pairing of the sides in the names by crossings. -/
theorem sidePairing_eq (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g')
    (φ : 𝟙_ C ⟶ endsObject F (c.sideWord j false)) (ψ : 𝟙_ C ⟶ endsObject F (c.sideWord j true))
    (φ₀ : 𝟙_ C ⟶ endsObject F (c.crossWord j false))
    (ψ₀ : 𝟙_ C ⟶ endsObject F (reverseEnds (c.crossWord j false)))
    (hφ : HEq φ₀ φ) (hψ : HEq ψ₀ ψ) :
    c.sidePairing k hF j φ ψ = TuraevViro.statePairing F k (c.crossWord j false) φ₀ ψ₀ := by
  have main : ∀ (g : Fin n → Fin n), F ∘ g = F → ∀ (W R : List (TangleEnd (Fin n))),
      StringNet.renameEnds g W = R → ∀ (x : 𝟙_ C ⟶ endsObject F R)
      (y : 𝟙_ C ⟶ endsObject F (reverseEnds R)) (x₀ : 𝟙_ C ⟶ endsObject F W)
      (y₀ : 𝟙_ C ⟶ endsObject F (reverseEnds W)), HEq x x₀ → HEq y y₀ →
      TuraevViro.statePairing F k R x y = TuraevViro.statePairing F k W x₀ y₀ := by
    intro g hg W R hR x y x₀ y₀ hx hy
    subst hR
    have : ∀ (G : Fin n → C), G = F → ∀ (a : 𝟙_ C ⟶ endsObject G W)
        (b : 𝟙_ C ⟶ endsObject G (reverseEnds W)), HEq a x₀ → HEq b y₀ →
        TuraevViro.statePairing G k W a b = TuraevViro.statePairing F k W x₀ y₀ := by
      rintro G rfl a b ha hb
      rw [eq_of_heq ha, eq_of_heq hb]
    rw [← this (F ∘ g) hg (x₀ ≫ eqToHom (by rw [hg])) (y₀ ≫ eqToHom (by rw [hg]))
      (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)]
    exact TuraevViro.statePairing_renameEnds F g k W (hx.trans (comp_eqToHom_heq ..).symm)
      (hy.trans (comp_eqToHom_heq ..).symm)
  refine main (fun p => (c.sideEnd false p).1) (funext fun p => (colour_sideEnd hF false p).1)
    (c.crossWord j false) (c.sideWord j false) ?_ φ _ φ₀ ψ₀ hφ.symm ?_
  · simp only [crossWord, sideWord, StringNet.renameEnds, List.map_map, cond_false]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, StringNet.renameEnd, crossEnd]
    exact Prod.ext rfl (colour_sideEnd hF false p).2.symm
  · exact (comp_eqToHom_heq ψ (c.endsObject_sideWord_true hF j)).trans hψ.symm

variable {g₁ g₁' n₁ : ℕ} {c₁ : CrossingCode g₁ g₁' n₁} {F₁ : Fin n₁ → C}

/-- Codes whose sides correspond under bijections of crossings and of segments, some of them
reversed, have the same terms at colours that correspond by isomorphisms. -/
theorem colouredTerm_congr (h : c.IsSimple) (h₁ : c₁.IsSimple)
    (hF : ∀ p, F (c.nextUpper p) = F p) (hF₁ : ∀ p, F₁ (c₁.nextUpper p) = F₁ p)
    (π σ : Fin n ≃ Fin n₁) (rev : Fin n → Bool) (θ : ∀ p, F p ≅ endObject F₁ (σ p, !rev p))
    (hθ : ∀ p, HEq (θ (c.nextUpper p)).hom (θ p).hom)
    (hrev : ∀ p, rev (c.nextUpper p) = rev p)
    (hσ : ∀ p, F₁ (σ (c.nextUpper p)) = F₁ (σ p)) (hπ : ∀ p, F₁ (π p) = F₁ (σ p))
    (hpos : ∀ p, c₁.isPositive (π p) = (c.isPositive p ^^ rev p))
    (hside : ∀ left p, (σ (c.sideEnd left p).1,
      (c.sideEnd left p).2 ^^ rev (c.sideEnd left p).1) = c₁.sideEnd left (π p))
    (τ : Fin g' ≃ Fin g₁') (hlower : ∀ j, (c.lower j).map π ~r c₁.lower (τ j)) :
    c₁.colouredTerm k hF₁ = c.colouredTerm k hF := by
  have hcut : ∀ j, ∃ A B : List (Fin n), c.lower j = A ++ B ∧
      c₁.lower (τ j) = B.map π ++ A.map π := fun j => by
    obtain ⟨m, hm⟩ := hlower j
    refine ⟨(c.lower j).take (m % ((c.lower j).map π).length),
      (c.lower j).drop (m % ((c.lower j).map π).length), (List.take_append_drop ..).symm, ?_⟩
    rw [← hm, List.rotate_eq_drop_append_take_mod, List.map_drop, List.map_take]
  choose A B hA hB using hcut
  -- the isomorphisms of ends, named by segments and by crossings
  let e : EndsIso F F₁ := EndsIso.ofEdges σ rev θ
  let θ₀ : ∀ p, F p ≅ endObject F₁ (π p, !rev p) := fun p =>
    θ p ≪≫ eqToIso (by simp only [endObject, hπ p])
  let e₀ : EndsIso F F₁ := EndsIso.ofEdges π rev θ₀
  have hmap : ∀ left (L : List (Fin n)),
      (L.map (c.sideEnd left)).map e.map = (L.map π).map (c₁.sideEnd left) := fun left L => by
    simp only [List.map_map]
    exact List.map_congr_left fun p _ => hside left p
  have hmap₀ : ∀ left (L : List (Fin n)),
      (L.map (c.crossEnd left)).map e₀.map = (L.map π).map (c₁.crossEnd left) := fun left L => by
    simp only [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show ((π p, (left == c.isPositive p) ^^ rev p) : TangleEnd (Fin n₁)) =
      (π p, left == c₁.isPositive (π p))
    rw [hpos]
    cases left <;> cases c.isPositive p <;> cases rev p <;> rfl
  have hhalf : ∀ left p, endObject F (c.sideEnd left p) = endObject F (c.crossEnd left p) ∧
      endObject F₁ (e.map (c.sideEnd left p)) = endObject F₁ (e₀.map (c.crossEnd left p)) ∧
      HEq (e.iso (c.sideEnd left p)).hom (e₀.iso (c.crossEnd left p)).hom := by
    intro left p
    have hq : ∀ q b, c.sideEnd left p = (q, b) → b = (left == c.isPositive p) ∧ F q = F p ∧
        F₁ (σ q) = F₁ (π p) ∧ rev q = rev p ∧ HEq (θ q).hom (θ₀ p).hom := by
      intro q b hqb
      have hθ₀ : HEq (θ₀ p).hom (θ p).hom :=
        comp_eqToHom_heq _ (by simp only [endObject, hπ p])
      cases hl : (left == c.isPositive p)
      · simp only [sideEnd, hl, cond_false, Prod.mk.injEq] at hqb
        obtain ⟨rfl, rfl⟩ := hqb
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [← hF (c.nextUpper.symm p), Equiv.apply_symm_apply]
        · rw [hπ, ← hσ (c.nextUpper.symm p), Equiv.apply_symm_apply]
        · rw [← hrev (c.nextUpper.symm p), Equiv.apply_symm_apply]
        · have := hθ (c.nextUpper.symm p)
          rw [Equiv.apply_symm_apply] at this
          exact this.symm.trans hθ₀.symm
      · simp only [sideEnd, hl, cond_true, Prod.mk.injEq] at hqb
        obtain ⟨rfl, rfl⟩ := hqb
        exact ⟨rfl, rfl, (hπ p).symm, rfl, hθ₀.symm⟩
    obtain ⟨hb, hF', hF₁', hr, hθ'⟩ := hq _ _ (Prod.mk.eta).symm
    have hobj : endObject F (c.sideEnd left p) = endObject F (c.crossEnd left p) := by
      simp only [crossEnd, endObject, hb, hF']
    refine ⟨hobj, ?_, ?_⟩
    · simp only [e, e₀, EndsIso.ofEdges, crossEnd, endObject, hb, hr, hF₁']
    · show HEq (EndsIso.halfIso (c.sideEnd left p).1 _ _ (c.sideEnd left p).2 _).hom
        (EndsIso.halfIso p _ _ (left == c.isPositive p) _).hom
      rw [hb]
      exact EndsIso.halfIso_heq hF' hF₁' hr _ hθ'
  -- the vectors carried over
  have hrR : ∀ j, (c.sideWord j false).map e.map = ((A j).map (c.sideEnd false)).map e.map ++
      ((B j).map (c.sideEnd false)).map e.map := fun j => by
    simp [sideWord, hA j]
  have hrR' : ∀ j, ((B j).map (c.sideEnd false)).map e.map ++
      ((A j).map (c.sideEnd false)).map e.map = c₁.sideWord (τ j) false := fun j => by
    rw [hmap, hmap, ← List.map_append, ← hB j]; rfl
  have hrL : ∀ j, (c.sideWord j true).map e.map =
      ((B j).reverse.map (c.sideEnd true)).map e.map ++
        ((A j).reverse.map (c.sideEnd true)).map e.map := fun j => by
    simp [sideWord, hA j]
  have hrL' : ∀ j, ((A j).reverse.map (c.sideEnd true)).map e.map ++
      ((B j).reverse.map (c.sideEnd true)).map e.map = c₁.sideWord (τ j) true := fun j => by
    rw [hmap, hmap, ← List.map_append, List.map_reverse, List.map_reverse, ← List.reverse_append,
      ← hB j]; rfl
  let Φ := fun j => e.stateEquiv k (c.sideWord j false) (hrR j) (hrR' j)
  let Ψ := fun j => e.stateEquiv k (c.sideWord j true) (hrL j) (hrL' j)
  refine pairingContraction_congr (c.sidePairing k hF) (c.sidePairing_flip_bijective hF)
    (c₁.sidePairing k hF₁) (c₁.sidePairing_flip_bijective hF₁) τ Φ Ψ (fun j φ ψ => ?_)
    (h.scalarMap k) _ fun φ ψ => ?_
  · -- the pairings
    have hcR : (c.crossWord j false).map e₀.map = ((A j).map (c.crossEnd false)).map e₀.map ++
        ((B j).map (c.crossEnd false)).map e₀.map := by
      simp [crossWord, hA j]
    have hcR' : ((B j).map (c.crossEnd false)).map e₀.map ++
        ((A j).map (c.crossEnd false)).map e₀.map = c₁.crossWord (τ j) false := by
      rw [hmap₀, hmap₀, ← List.map_append, ← hB j]; rfl
    have hcL : (reverseEnds (c.crossWord j false)).map e₀.map =
        ((B j).reverse.map (c.crossEnd true)).map e₀.map ++
          ((A j).reverse.map (c.crossEnd true)).map e₀.map := by
      rw [reverseEnds_crossWord]; simp [crossWord, hA j]
    have hcL' : ((A j).reverse.map (c.crossEnd true)).map e₀.map ++
        ((B j).reverse.map (c.crossEnd true)).map e₀.map =
          reverseEnds (c₁.crossWord (τ j) false) := by
      rw [reverseEnds_crossWord, hmap₀, hmap₀, ← List.map_append, List.map_reverse,
        List.map_reverse, ← List.reverse_append, ← hB j]; rfl
    let φ₀ := φ ≫ eqToHom (endsObject_crossWord hF j false).symm
    let ψ₀ := ψ ≫ eqToHom ((endsObject_crossWord hF j true).symm.trans
      (congrArg (endsObject F) (reverseEnds_crossWord c j).symm))
    have hφ₀ : HEq φ₀ φ := comp_eqToHom_heq ..
    have hψ₀ : HEq ψ₀ ψ := comp_eqToHom_heq ..
    have hΦ : HEq (e₀.stateEquiv k _ hcR hcR' φ₀) (Φ j φ) :=
      e₀.stateEquiv_heq k e (c.crossEnd false) (c.sideEnd false) (A j) (B j)
        (fun p _ => (hhalf false p).1.symm) (fun p _ => (hhalf false p).2.1.symm)
        (fun p _ => (hhalf false p).2.2.symm) (by simp [crossWord, hA j])
        (by simp [sideWord, hA j]) hcR hcR' (hrR j) (hrR' j) hφ₀
    have hΨ : HEq (e₀.stateEquiv k _ hcL hcL' ψ₀) (Ψ j ψ) :=
      e₀.stateEquiv_heq k e (c.crossEnd true) (c.sideEnd true) (B j).reverse (A j).reverse
        (fun p _ => (hhalf true p).1.symm) (fun p _ => (hhalf true p).2.1.symm)
        (fun p _ => (hhalf true p).2.2.symm)
        (by rw [reverseEnds_crossWord]; simp [crossWord, hA j])
        (by simp [sideWord, hA j]) hcL hcL' (hrL j) (hrL' j) hψ₀
    rw [c.sidePairing_eq k hF j φ ψ φ₀ ψ₀ hφ₀ hψ₀,
      c₁.sidePairing_eq k hF₁ (τ j) _ _ _ _ hΦ hΨ]
    have ev := (StringNet.Block.evaluates_statePairing k _ φ₀ ψ₀).transport e₀
    have hsim : StringNet.Block.Similar
        [(⟨_, ψ₀⟩ : StringNet.Block F).transport e₀, (⟨_, φ₀⟩ : StringNet.Block F).transport e₀]
        [⟨_, e₀.stateEquiv k _ hcL hcL' ψ₀⟩, ⟨_, e₀.stateEquiv k _ hcR hcR' φ₀⟩] :=
      ⟨_, .cons (e₀.isRotation_stateEquiv k _ hcL hcL' ψ₀)
        (.cons (e₀.isRotation_stateEquiv k _ hcR hcR' φ₀) .nil), List.Perm.refl _⟩
    have := StringNet.Block.Evaluates.unique
      (by simpa [StringNet.Block.darts, reverseEnds_crossWord] using h₁.nodup_crossWord (τ j))
      (.similar hsim.symm ev) (StringNet.Block.evaluates_statePairing k _
        (e₀.stateEquiv k _ hcR hcR' φ₀) (e₀.stateEquiv k _ hcL hcL' ψ₀))
    simpa [endScalar_smul_id] using (congrArg (endScalar k) this).symm
  · -- the blocks
    rw [IsSimple.scalarMap_apply]
    set φ₁ := Equiv.piCongrLeft (fun j => 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j false)) τ
      fun j => Φ j (φ j) with hφ₁
    set ψ₁ := Equiv.piCongrLeft (fun j => 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j true)) τ
      fun j => Ψ j (ψ j) with hψ₁
    have hsim : StringNet.Block.Similar ((c.sideBlocks φ ψ).map (StringNet.Block.transport e))
        (c₁.sideBlocks φ₁ ψ₁) := by
      refine ⟨(List.finRange g').flatMap fun j =>
        [⟨_, ψ₁ (τ j)⟩, ⟨_, φ₁ (τ j)⟩], ?_, ?_⟩
      · simp only [sideBlocks, List.map_flatMap, List.map_cons, List.map_nil]
        induction List.finRange g' with
        | nil => exact .nil
        | cons j L ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          refine .cons ?_ (.cons ?_ ih)
          · rw [hψ₁, Equiv.piCongrLeft_apply_apply]
            exact e.isRotation_stateEquiv k _ _ _ _
          · rw [hφ₁, Equiv.piCongrLeft_apply_apply]
            exact e.isRotation_stateEquiv k _ _ _ _
      · have hp : ((List.finRange g').map τ).Perm (List.finRange g₁') :=
          (List.perm_ext_iff_of_nodup ((List.nodup_finRange g').map τ.injective)
            (List.nodup_finRange g₁')).2 (fun a => by simpa using τ.surjective a)
        have := hp.flatMap_right
          fun j => [(⟨_, ψ₁ j⟩ : StringNet.Block F₁), ⟨_, φ₁ j⟩]
        rwa [List.flatMap_map] at this
    by_cases hex : ∃ z, StringNet.Block.Evaluates (c.sideBlocks φ ψ) z
    · obtain ⟨z, hz⟩ := hex
      rw [StringNet.Block.scalarValue_eq k (h.nodup_darts_sideBlocks φ ψ) hz]
      exact StringNet.Block.scalarValue_eq k (h₁.nodup_darts_sideBlocks φ₁ ψ₁)
        (.similar hsim.symm (hz.transport e))
    · rw [show StringNet.Block.scalarValue k (c.sideBlocks φ ψ) = 0 from dif_neg hex]
      refine dif_neg fun ⟨z₁, hz₁⟩ => hex ?_
      have inv : ∀ (X : C) (q : Fin n₁) (p : Fin n) (r : Bool), X = F p →
          (X ≅ endObject F₁ (q, !r)) → Nonempty (F₁ q ≅ endObject F (p, !r)) := by
        rintro X q p r rfl t
        cases r
        · exact ⟨t.symm⟩
        · exact ⟨(EndsIso.halfIso p q true false t).symm⟩
      let θ' : ∀ q, F₁ q ≅ endObject F (σ.symm q, !rev (σ.symm q)) := fun q =>
        eqToIso (congrArg F₁ (σ.apply_symm_apply q).symm) ≪≫
          (inv (F (σ.symm q)) (σ (σ.symm q)) (σ.symm q) _ rfl (θ (σ.symm q))).some
      let e' : EndsIso F₁ F := EndsIso.ofEdges σ.symm (fun q => rev (σ.symm q)) θ'
      have hT := (StringNet.Block.Evaluates.similar hsim hz₁).transport e'
      refine StringNet.Block.exists_evaluates_of_words hT id _ ?_
      simp only [List.map_map]
      refine List.map_congr_left fun Bl _ => ?_
      simp only [Function.comp_apply, StringNet.Block.transport, List.map_map]
      refine ((List.map_congr_left fun a _ => ?_).trans (List.map_id _)).symm
      simp [e, e', EndsIso.ofEdges, StringNet.renameEnd]

end CrossingCode

end Canon
