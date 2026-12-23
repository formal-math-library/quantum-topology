import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DualBases
import Canon.Lemmas.Supplements.LevinWen.SplitIsometry
import Canon.StringNet.SplitEdge.Witnesses.MiddleVertex

/-!
# The amplitude of a loop on split links

A loop around a plaquette of the graph with a vertex in the middle of every link is merged into both
halves of every link on the boundary. The vertex between the halves gives the trace of the two
merging morphisms, one after the other, so only equal elements of the dual bases contribute, and the
amplitude is that of the loop on whole links.

## Main results

* `Supplements.LevinWen.sum_mergedPairing_halved`: the sums over the dual bases.
* `Supplements.LevinWen.loopAmplitude_halved`: the amplitudes.
-/

universe v u t

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet DaggerCategory
  FurtherTheory.StringNet CombinatorialMapB TensorNetwork StateSum
open scoped Classical

section Combinatorics

variable {D V E F : Type t} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- A half of a link is on the boundary of the plaquettes that the link bounds. -/
theorem plaquetteHasLink_halved {p : F} {h : D} :
    PlaquetteHasLink (halved Γ) p h ↔ PlaquetteHasLink Γ p (Γ.edge h) := by
  constructor
  · rintro ⟨k | k, hp, rfl⟩
    · exact ⟨k, hp, rfl⟩
    · exact ⟨Γ.flip k, hp, Γ.edge_flip_eq k⟩
  · rintro ⟨k, hp, he⟩
    rcases (Γ.edge_eq_iff k h).1 he with rfl | rfl
    · exact ⟨Sum.inl _, hp, rfl⟩
    · exact ⟨Sum.inr (Γ.flip k), (congrArg Γ.face (Γ.flip_flip k)).trans hp, rfl⟩

/-- The old vertices are at the corners of the same plaquettes. -/
theorem plaquetteHasVertex_halved_inl {p : F} {v : V} :
    PlaquetteHasVertex (halved Γ) p (Sum.inl v) ↔ PlaquetteHasVertex Γ p v := by
  constructor
  · rintro ⟨k | k, hp, hv⟩
    · exact ⟨k, hp, Sum.inl.inj hv⟩
    · exact (Sum.inr_ne_inl hv).elim
  · rintro ⟨k, hp, hv⟩
    exact ⟨Sum.inl k, hp, congrArg Sum.inl hv⟩

/-- The middle of a link is at a corner of the plaquettes that the link bounds. -/
theorem plaquetteHasVertex_halved_inr {p : F} {e : E} :
    PlaquetteHasVertex (halved Γ) p (Sum.inr e) ↔ PlaquetteHasLink Γ p e := by
  constructor
  · rintro ⟨k | k, hp, hv⟩
    · exact (Sum.inl_ne_inr hv).elim
    · exact ⟨Γ.flip k, hp, (Γ.edge_flip_eq k).trans (Sum.inr.inj hv)⟩
  · rintro ⟨k, hp, hv⟩
    exact ⟨Sum.inr (Γ.flip k), (congrArg Γ.face (Γ.flip_flip k)).trans hp,
      congrArg Sum.inr ((Γ.edge_flip_eq k).trans hv)⟩

/-- A product over the corners of a plaquette of the graph with a vertex in the middle of every
link. -/
theorem prod_halved [Fintype V] [Fintype E] {p : F}
    {f' : {v // PlaquetteHasVertex (halved Γ) p v} → ℂ} {f : {v // PlaquetteHasVertex Γ p v} → ℂ}
    {g : {e // PlaquetteHasLink Γ p e} → ℂ} (hf : ∀ v hv hv', f' ⟨Sum.inl v, hv⟩ = f ⟨v, hv'⟩)
    (hg : ∀ e he he', f' ⟨Sum.inr e, he⟩ = g ⟨e, he'⟩) :
    ∏ v, f' v = (∏ e, g e) * ∏ v, f v := by
  rw [mul_comm]
  refine (Fintype.prod_equiv (Equiv.subtypeSum.trans ((Equiv.subtypeEquivRight fun v =>
    plaquetteHasVertex_halved_inl).sumCongr (Equiv.subtypeEquivRight fun e =>
      plaquetteHasVertex_halved_inr))) _ (Sum.elim f g) ?_).trans (Fintype.prod_sum_type _)
  rintro ⟨v | e, h⟩
  · exact hf _ _ _
  · exact hg _ _ _

end Combinatorics

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}

/-- With loops next to it a half of a link has the colour of the link with loops. -/
theorem loopColour_halved (a : F → C) (X : E → C) (h : D) :
    loopColour (halvedOrientation o) a (fun h => X (Γ.edge h)) h =
      loopColour o a X (Γ.edge h) := by
  cases ho : o.1 h with
  | true =>
    have h1 := posDart_edge_of_pos (halved Γ).dual (halvedOrientation o) (d := Sum.inl h) ho
    have h2 := posDart_edge_of_pos Γ.dual o ho
    change posDart (halved Γ).dual (halvedOrientation o) h = Sum.inl h at h1
    change posDart Γ.dual o (Γ.edge h) = h at h2
    rw [loopColour, loopColour, h1, h2, ← vert_flip_eq_vert_next, ← vert_flip_eq_vert_next]
    rfl
  | false =>
    have h1 := posDart_edge_of_neg (halved Γ).dual (halvedOrientation o) (d := Sum.inl h) ho
    have h2 := posDart_edge_of_neg Γ.dual o ho
    change posDart (halved Γ).dual (halvedOrientation o) h = Sum.inr h at h1
    change posDart Γ.dual o (Γ.edge h) = Γ.flip h at h2
    rw [loopColour, loopColour, h1, h2, ← vert_flip_eq_vert_next, ← vert_flip_eq_vert_next]
    change _ = (((a (Γ.face (Γ.flip h)))ᘁ : C) ⊗ _) ⊗ a (Γ.face (Γ.flip (Γ.flip h)))
    rw [Γ.flip_flip]
    rfl

/-- The word of an old vertex does not change. -/
theorem boundaryWord_halved_inl {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} (X : E → C) (v : V) :
    boundaryWord (halved Γ).dual (halvedOrientation o)
        (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => X (Γ.edge h)) (Sum.inl v) =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) X v := by
  let φ : D → D ⊕ D := fun d => Sum.inr (Γ.flip d)
  have hnext : ∀ d, φ ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) =
      ((halved Γ).dual.rot⁻¹ * (halved Γ).dual.flip) (φ d) := fun d =>
    congrArg Sum.inr (Γ.flip.apply_symm_apply _)
  exact boundaryWord_rename (φ := φ) (M := Γ.dual) (M' := (halved Γ).dual)
    (fun v => (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)) (fun d _ => hnext d)
    (fun d d' _ _ h => Γ.flip.injective (Sum.inr_injective h)) (congrArg Sum.inr (Γ.flip_flip _))
    (fun d _ => (congrArg not (o.2 d)).trans (Bool.not_not _))
    fun d _ => congrArg X (Γ.edge_flip_eq d)

end Colour

section Amplitude

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {p : F} (A : C) {l l' : E → SimpleClass C}
  (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
  (hl' : ∀ h, ¬ PlaquetteHasLink (halved Γ) p h → l' (Γ.edge h) = l (Γ.edge h))
  {x : ∀ e : {e // PlaquetteHasLink Γ p e},
    loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out}
  {y : ∀ e : {e // PlaquetteHasLink Γ p e},
    (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1}
  {x' : ∀ h : {h // PlaquetteHasLink (halved Γ) p h}, loopColour (halvedOrientation o)
    (loopAt p A) (fun h => (l (Γ.edge h)).out) h.1 ⟶ (l' (Γ.edge h.1)).out}
  {y' : ∀ h : {h // PlaquetteHasLink (halved Γ) p h}, (l' (Γ.edge h.1)).out ⟶
    loopColour (halvedOrientation o) (loopAt p A) (fun h => (l (Γ.edge h)).out) h.1}

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [Fintype V] [Fintype E] in
/-- The loop is merged into a half of a link as into the link. -/
theorem mergeMaps_halved {h : D} (hx : ∀ hh hh', HEq (x ⟨Γ.edge h, hh⟩) (x' ⟨h, hh'⟩))
    (hy : ∀ hh hh', HEq (y ⟨Γ.edge h, hh⟩) (y' ⟨h, hh'⟩)) :
    HEq (mergeMaps A hl x y (Γ.edge h))
      (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A hl'
        x' y' h) := by
  have hc := loopColour_halved (o := o) (loopAt p A) (fun e => (l e).out) h
  unfold mergeMaps
  by_cases he : PlaquetteHasLink Γ p (Γ.edge h)
  · rw [dif_pos he, dif_pos (plaquetteHasLink_halved.2 he)]
    have key : ∀ {P P' Q : C} (_ : P = P') {x : P ⟶ Q} {x' : P' ⟶ Q} {y : Q ⟶ P} {y' : Q ⟶ P'},
        HEq x x' → HEq y y' → HEq (x, y) (x', y') := by
      rintro P _ Q rfl x x' y y' h h'
      rw [eq_of_heq h, eq_of_heq h']
    exact key hc.symm (hx _ _) (hy _ _)
  · rw [dif_neg he, dif_neg (mt plaquetteHasLink_halved.1 he)]
    unfold farIso
    have key : ∀ {P P' Q R : C} (_ : P = P') (e : P = Q) (e' : P' = Q) (i : Q ≅ R),
        HEq ((eqToIso e ≪≫ i).hom, (eqToIso e ≪≫ i).inv)
          ((eqToIso e' ≪≫ i).hom, (eqToIso e' ≪≫ i).inv) := by
      rintro P _ Q R rfl e e' i
      rfl
    exact key hc.symm _ _ _

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [Fintype V] [Fintype E] in
/-- The loop changes the old vertices as before. -/
theorem mergedVertex_halved_inl {v : V} (hx : ∀ h hh hh', HEq (x ⟨Γ.edge h, hh⟩) (x' ⟨h, hh'⟩))
    (hy : ∀ h hh hh', HEq (y ⟨Γ.edge h, hh⟩) (y' ⟨h, hh'⟩))
    {ψ : 𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v}
    {ψ' : 𝟙_ C ⟶ boundaryWord (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => (l (Γ.edge h)).out)
      (Sum.inl v)}
    (hψ : HEq ψ ψ') :
    HEq (cornerVertex o (fun v => Γ.flip (first.1 v)) (loopAt p A) (fun _ => η_ _ _)
          (fun e => (l e).out) v ψ ≫
        listMap (fun d => signedMap (o.1 d) (mergeMaps A hl x y (Γ.edge d)).1
          (mergeMaps A hl x y (Γ.edge d)).2) (walk Γ.dual (Γ.flip (first.1 v))))
      (cornerVertex (halvedOrientation o) (fun v => (halved Γ).flip ((halvedFirst o first).1 v))
          (loopAt p A) (fun _ => η_ _ _) (fun h => (l (Γ.edge h)).out) (Sum.inl v) ψ' ≫
        listMap (fun d => signedMap ((halvedOrientation o).1 d)
            (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A
              hl' x' y' ((halved Γ).edge d)).1
            (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A
              hl' x' y' ((halved Γ).edge d)).2)
          (walk (halved Γ).dual ((halved Γ).flip ((halvedFirst o first).1 (Sum.inl v))))) := by
  let φ : D → D ⊕ D := fun d => Sum.inr (Γ.flip d)
  have hnext : ∀ d, φ ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) =
      ((halved Γ).dual.rot⁻¹ * (halved Γ).dual.flip) (φ d) := fun d =>
    congrArg Sum.inr (Γ.flip.apply_symm_apply _)
  exact mergedVertex_heq (φ := φ) (M := Γ.dual) (M' := (halved Γ).dual)
    (dual_face_first (first := first)) (fun d _ => hnext d)
    (fun d d' _ _ h => Γ.flip.injective (Sum.inr_injective h)) (congrArg Sum.inr (Γ.flip_flip _))
    (fun d _ => (congrArg not (o.2 d)).trans (Bool.not_not _))
    (fun d _ => congrArg (fun d => loopAt p A (Γ.face d)) (Γ.flip_flip d))
    (fun d _ => congrArg (fun e => (l e).out) (Γ.edge_flip_eq d))
    (fun d _ => congrArg (fun e => (l' e).out) (Γ.edge_flip_eq d)) hψ
    fun d _ => (by rw [Γ.edge_flip_eq] : HEq (mergeMaps A hl x y (Γ.edge d))
      (mergeMaps A hl x y (Γ.edge (Γ.flip d)))).trans (mergeMaps_halved A hl hl' (hx _) (hy _))

variable [IsUnitarySphericalFusion C]

omit [Fintype V] [Fintype E] in
/-- The vertex in the middle of a link gives the trace of the morphisms that merge the loop into the
two halves. -/
theorem daggerInner_halved_inr {e : E}
    {ψ : 𝟙_ C ⟶ boundaryWord (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => (l (Γ.edge h)).out)
      (Sum.inr e)}
    {χ : 𝟙_ C ⟶ boundaryWord (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => (l' (Γ.edge h)).out)
      (Sum.inr e)}
    {α β : ℂ} (hψ : HEq ψ (α • cup (l e).out)) (hχ : HEq χ (β • cup (l' e).out))
    (hq : PlaquetteHasLink (halved Γ) p (posDart Γ.dual o e))
    (hq' : PlaquetteHasLink (halved Γ) p (Γ.flip (posDart Γ.dual o e)))
    {y : (l' (Γ.edge (posDart Γ.dual o e))).out ⟶ loopColour (halvedOrientation o) (loopAt p A)
      (fun h => (l (Γ.edge h)).out) (posDart Γ.dual o e)} (hy : HEq (y' ⟨_, hq'⟩) y) :
    daggerInner (cornerVertex (halvedOrientation o)
          (fun v => (halved Γ).flip ((halvedFirst o first).1 v))
          (loopAt p A) (fun _ => η_ _ _) (fun h => (l (Γ.edge h)).out) (Sum.inr e) ψ ≫
        listMap (fun d => signedMap ((halvedOrientation o).1 d)
            (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A
              hl' x' y' ((halved Γ).edge d)).1
            (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A
              hl' x' y' ((halved Γ).edge d)).2)
          (walk (halved Γ).dual ((halved Γ).flip ((halvedFirst o first).1 (Sum.inr e))))) χ =
      α * starRingEnd ℂ β * PivotalCategoryB.scalarTrace ℂ (y ≫ x' ⟨_, hq⟩) := by
  obtain ⟨hp, hpe⟩ := posDart_spec Γ.dual o e
  have h2 : Function.minimalPeriod ((halved Γ).dual.rot⁻¹ * (halved Γ).dual.flip)
      (Sum.inl (posDart Γ.dual o e)) = 2 :=
    Function.minimalPeriod_eq_prime (congrArg Sum.inl (Γ.flip_flip _))
      fun h => Γ.flip_ne _ (Sum.inl_injective h)
  have hm : ∀ h (hh : PlaquetteHasLink (halved Γ) p h), mergeMaps (Γ := halved Γ)
      (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A hl' x' y' h =
        (x' ⟨h, hh⟩, y' ⟨h, hh⟩) := fun h hh => dif_pos hh
  have hcup : ∀ {l : E → SimpleClass C} {α : ℂ}, HEq (α • cup (l e).out)
      (α • cup (l (Γ.edge (posDart Γ.dual o e))).out) := by
    intro l α
    have hpe' : Γ.edge (posDart Γ.dual o e) = e := hpe
    rw [hpe']
  exact (daggerInner_bigon (M := (halved Γ).dual) (o := halvedOrientation o)
    (base := fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (loopAt p A)
    (X := fun h => (l (Γ.edge h)).out) (W := fun h => (l' (Γ.edge h)).out) (f := Sum.inr e)
    h2 hp ((o.2 _).trans (congrArg not hp))
    (congrArg (fun e => (l e).out) (Γ.edge_flip_eq _))
    (congrArg (fun e => (l' e).out) (Γ.edge_flip_eq _))
    (mergeMaps (Γ := halved Γ) (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) A hl'
      x' y')
    ((heq_of_eq (congrArg Prod.snd (hm _ hq'))).trans hy) (hψ.trans hcup) (hχ.trans hcup)).trans
    (congrArg (fun x => _ * PivotalCategoryB.scalarTrace ℂ (y ≫ x)) (congrArg Prod.fst (hm _ hq)))

variable (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1)
  (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1)
  (ψ' : ∀ v : {v // PlaquetteHasVertex (halved Γ) p v},
    𝟙_ C ⟶ boundaryWord (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => (l (Γ.edge h)).out) v.1)
  (χ' : ∀ v : {v // PlaquetteHasVertex (halved Γ) p v},
    𝟙_ C ⟶ boundaryWord (halved Γ).dual (halvedOrientation o)
      (fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (fun h => (l' (Γ.edge h)).out) v.1)
  (hψ : ∀ v hv hv', HEq (ψ ⟨v, hv⟩) (ψ' ⟨Sum.inl v, hv'⟩))
  (hχ : ∀ v hv hv', HEq (χ ⟨v, hv⟩) (χ' ⟨Sum.inl v, hv'⟩)) {α β : E → ℂ}
  (hψ' : ∀ e he, HEq (ψ' ⟨Sum.inr e, he⟩) (α e • cup (l e).out))
  (hχ' : ∀ e he, HEq (χ' ⟨Sum.inr e, he⟩) (β e • cup (l' e).out))

include hψ hχ hψ' hχ' in
/-- Summed over dual bases for both halves of every link, a loop on split links gives what it gives
on whole links, summed over dual bases for every link. -/
theorem sum_mergedPairing_halved {n : E → ℕ}
    (b : ∀ e, Fin (n e) → (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out))
    (b' : ∀ e, Fin (n e) → ((l' e).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e))
    (hb : ∀ e i j, PivotalCategoryB.scalarTrace ℂ (b' e j ≫ b e i) = if i = j then 1 else 0) :
    ∑ m : ∀ h : {h // PlaquetteHasLink (halved Γ) p h}, Fin (n (Γ.edge h.1)),
        mergedPairing (Γ := halved Γ) (first := halvedFirst o first) (l := fun h => l (Γ.edge h))
          (l' := fun h => l' (Γ.edge h)) A hl' ψ' χ'
          (fun h => eqToHom (loopColour_halved (loopAt p A) (fun e => (l e).out) h.1) ≫
            b (Γ.edge h.1) (m h))
          (fun h => b' (Γ.edge h.1) (m h) ≫
            eqToHom (loopColour_halved (loopAt p A) (fun e => (l e).out) h.1).symm) =
      (∏ e : {e // PlaquetteHasLink Γ p e}, α e.1 * starRingEnd ℂ (β e.1)) *
        ∑ m : ∀ e : {e // PlaquetteHasLink Γ p e}, Fin (n e.1),
          mergedPairing A hl ψ χ (fun e => b e.1 (m e)) fun e => b' e.1 (m e) := by
  have hsplit : ∀ e (he : PlaquetteHasVertex (halved Γ) p (Sum.inr e)),
      PlaquetteHasLink (halved Γ) p (posDart Γ.dual o e) ∧
        PlaquetteHasLink (halved Γ) p (Γ.flip (posDart Γ.dual o e)) := fun e he => by
    have hpe : Γ.edge (posDart Γ.dual o e) = e := (posDart_spec Γ.dual o e).2
    rw [plaquetteHasLink_halved, plaquetteHasLink_halved, Γ.edge_flip_eq, hpe]
    exact ⟨plaquetteHasVertex_halved_inr.1 he, plaquetteHasVertex_halved_inr.1 he⟩
  rw [Finset.mul_sum]
  let copy (m : ∀ e : {e // PlaquetteHasLink Γ p e}, Fin (n e.1))
      (h : {h // PlaquetteHasLink (halved Γ) p h}) : Fin (n (Γ.edge h.1)) :=
    m ⟨Γ.edge h.1, plaquetteHasLink_halved.1 h.2⟩
  have hcopy : Function.Injective copy := fun m m' h => funext fun e => by
    obtain ⟨e, he⟩ := e
    obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    exact congrFun h ⟨d, plaquetteHasLink_halved.2 he⟩
  have hmid (m : ∀ h : {h // PlaquetteHasLink (halved Γ) p h}, Fin (n (Γ.edge h.1))) {e : E}
      (he : PlaquetteHasVertex (halved Γ) p (Sum.inr e)) :=
    (daggerInner_halved_inr A hl'
      (x' := fun h => eqToHom (loopColour_halved (loopAt p A) (fun e => (l e).out) h.1) ≫
        b (Γ.edge h.1) (m h))
      (y' := fun h => b' (Γ.edge h.1) (m h) ≫
        eqToHom (loopColour_halved (loopAt p A) (fun e => (l e).out) h.1).symm)
      (hψ' e he) (hχ' e he) (hsplit e he).1 (hsplit e he).2
      (y := b' _ (Fin.cast (congrArg n (Γ.edge_flip_eq _)) (m ⟨_, (hsplit e he).2⟩)) ≫
        eqToHom (loopColour_halved (loopAt p A) (fun e => (l e).out) _).symm) (by
          have key : ∀ {e₁ e₂ : E} (he : e₁ = e₂) (i : Fin (n e₁)) {P₁ P₂ : C}
              (h₁ : loopColour o (loopAt p A) (fun e => (l e).out) e₁ = P₁)
              (h₂ : loopColour o (loopAt p A) (fun e => (l e).out) e₂ = P₂),
              HEq (b' e₁ i ≫ eqToHom h₁) (b' e₂ (Fin.cast (congrArg n he) i) ≫ eqToHom h₂) := by
            rintro e₁ _ rfl i P₁ P₂ rfl rfl
            rfl
          exact key (Γ.edge_flip_eq _) _ _ _)).trans
    (show _ = α e * starRingEnd ℂ (β e) * if (m ⟨_, (hsplit e he).1⟩ : ℕ) =
        m ⟨_, (hsplit e he).2⟩ then 1 else 0 by
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hb]
      exact congrArg _ (if_congr Fin.ext_iff rfl rfl))
  refine (Fintype.sum_of_injective copy hcopy _ _ (fun m hm => ?_) fun m => ?_).symm
  · by_contra hne
    unfold mergedPairing at hne
    have h1 : ∀ e (he : PlaquetteHasVertex (halved Γ) p (Sum.inr e)),
        (m ⟨_, (hsplit e he).1⟩ : ℕ) = m ⟨_, (hsplit e he).2⟩ := fun e he => by
      by_contra h
      have h3 := Finset.prod_ne_zero_iff.1 hne ⟨Sum.inr e, he⟩ (Finset.mem_univ _)
      have h4 := hmid m he
      dsimp only at h3 h4
      rw [if_neg h, mul_zero] at h4
      exact h3 h4
    refine hm ⟨fun e => Fin.cast (congrArg n (posDart_spec Γ.dual o e.1).2)
      (m ⟨_, (hsplit e.1 (plaquetteHasVertex_halved_inr.2 e.2)).1⟩), funext fun h => Fin.ext ?_⟩
    obtain ⟨h, hh⟩ := h
    have hv : ∀ {h' h''} (_ : h' = h'') (a) (b), (m ⟨h', a⟩ : ℕ) = m ⟨h'', b⟩ := by
      rintro h' _ rfl _ _
      rfl
    change (m ⟨posDart Γ.dual o (Γ.edge h), _⟩ : ℕ) = m ⟨h, hh⟩
    cases ho : o.1 h with
    | true => exact hv (posDart_edge_of_pos Γ.dual o ho) _ _
    | false =>
      exact (h1 _ (plaquetteHasVertex_halved_inr.2 (plaquetteHasLink_halved.1 hh))).trans
        (hv ((congrArg Γ.flip (posDart_edge_of_neg Γ.dual o ho)).trans (Γ.flip_flip h)) _ _)
  · symm
    refine prod_halved (fun v hv hv' => ?_) fun e he he' => ?_
    · have key : ∀ {P Q : C} (_ : P = Q) {u u' : 𝟙_ C ⟶ P} {w w' : 𝟙_ C ⟶ Q}, HEq u w → HEq u' w' →
          daggerInner w w' = daggerInner u u' := by
        rintro P _ rfl u u' w w' h h'
        rw [eq_of_heq h, eq_of_heq h']
      refine key ?_ (mergedVertex_halved_inl A hl hl' (fun h hh hh' => ?_) (fun h hh hh' => ?_)
        (hψ v hv' hv)) (hχ v hv' hv)
      · exact (boundaryWord_halved_inl (Γ := Γ) (fun e => (l' e).out) v).symm
      · have key : ∀ {P Q R : C} (e : P = Q) (f : Q ⟶ R), HEq f (eqToHom e ≫ f) := by
          rintro P _ R rfl f
          rw [eqToHom_refl, Category.id_comp]
        exact key _ _
      · have key : ∀ {P Q R : C} (e : P = Q) (f : R ⟶ P), HEq f (f ≫ eqToHom e) := by
          rintro P _ R rfl f
          rw [eqToHom_refl, Category.comp_id]
        exact key _ _
    · have hv : ∀ {e e'} (_ : e = e') (a) (b), (m ⟨e, a⟩ : ℕ) = m ⟨e', b⟩ := by
        rintro e _ rfl _ _
        rfl
      have h4 := hmid (copy m) he
      rw [if_pos (hv (Γ.edge_flip_eq _).symm _ _), mul_one] at h4
      exact h4

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C] [Fintype V] in
/-- Every link on the boundary has two halves there. -/
theorem prod_halves (f : E → ℂ) :
    ∏ h ∈ Finset.univ.filter (PlaquetteHasLink (halved Γ) p), f (Γ.edge h) =
      ∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p), f e ^ 2 := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := Γ.edge)
    (t := Finset.univ.filter (PlaquetteHasLink Γ p)) fun h hh => by
      simpa [plaquetteHasLink_halved] using hh]
  refine Finset.prod_congr rfl fun e he => ?_
  have hc : (Finset.univ.filter fun h => Γ.edge h = e).card = 2 := by
    rw [← card_darts_of_edge Γ e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.filter_filter, Finset.filter_congr fun h _ => and_iff_right_of_imp fun h =>
    plaquetteHasLink_halved.2 (h ▸ (Finset.mem_filter.1 he).2), ← hc, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun h hh => congrArg f (Finset.mem_filter.1 hh).2

include hψ hχ hψ' hχ' in
/-- **The amplitude of a loop on split links** is that on whole links, up to the factors by which
the vectors in the middle of the links differ from coevaluations. -/
theorem loopAmplitude_halved :
    loopAmplitude (halved Γ) (halvedOrientation o) (halvedFirst o first) p (fun h => l (Γ.edge h))
        (fun h => l' (Γ.edge h)) hl' ψ' χ' =
      (∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
        (α e * Real.sqrt (PivotalCategoryB.scalarDim ℂ (l e).out).re) *
          starRingEnd ℂ (β e * Real.sqrt (PivotalCategoryB.scalarDim ℂ (l' e).out).re)) *
        loopAmplitude Γ o first p l l' hl ψ χ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hbase : ∀ X Y : C, ∃ (b : Fin (Module.finrank ℂ (X ⟶ Y)) → (X ⟶ Y))
      (b' : Fin (Module.finrank ℂ (X ⟶ Y)) → (Y ⟶ X)),
      IsDualPair (tracePairing (scalarTraceForm ℂ) X Y) b b' ∧
        ∀ i j, PivotalCategoryB.scalarTrace ℂ (b' j ≫ b i) = if i = j then 1 else 0 := fun X Y => by
    have : Module.Finite ℂ (X ⟶ Y) := IsLocallyFinite.finite_hom (k := ℂ) X Y
    obtain ⟨b', hb, h⟩ := (isDualPair_traceBasis ℂ X Y).exists_dual_of_basis
      (Module.finBasis ℂ (X ⟶ Y))
    refine ⟨_, b', hb, fun i j => ?_⟩
    rw [← scalarTraceForm_apply ℂ IsFusion.unit_end, ← scalarTraceForm_comp_comm,
      ← tracePairing_apply, h, Module.Basis.repr_self, Finsupp.single_apply]
  choose b b' hb hδ using hbase
  have hcast : ∀ {P Q R : C} (e : P = Q), IsDualPair (tracePairing (scalarTraceForm ℂ) P R)
      (fun i => eqToHom e ≫ b Q R i) fun i => b' Q R i ≫ eqToHom e.symm := by
    rintro P _ R rfl
    simpa using hb P R
  have hsum : ∀ i : SimpleClass C, _ = _ := fun i =>
    (sum_prod_loopedVertex_eq (Γ := halved Γ) (first := halvedFirst o first)
      (l := fun h => l (Γ.edge h)) (l' := fun h => l' (Γ.edge h)) i.out hl' ψ' χ' _ _
      fun h => hcast (loopColour_halved (loopAt p i.out) (fun e => (l e).out) h.1)).trans
    ((sum_mergedPairing_halved i.out hl hl' ψ χ ψ' χ' hψ hχ hψ' hχ' (fun e => b _ _)
      (fun e => b' _ _) fun e => hδ _ _).trans (congrArg _ (sum_prod_loopedVertex_eq i.out hl ψ χ
        (fun e => b _ _) (fun e => b' _ _) fun e => hb _ _).symm))
  have hK : ∏ e : {e // PlaquetteHasLink Γ p e}, α e.1 * starRingEnd ℂ (β e.1) =
      ∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p), α e * starRingEnd ℂ (β e) :=
    (Finset.prod_subtype _ (by simp) fun e => α e * starRingEnd ℂ (β e)).symm
  unfold loopAmplitude
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hsum i, hK, prod_halves fun e => (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l e).out).re : ℂ) *
    (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l' e).out).re : ℂ)]
  simp only [map_mul, Complex.conj_ofReal, Finset.prod_mul_distrib, Finset.prod_pow]
  ring

end Amplitude

end Supplements.LevinWen
