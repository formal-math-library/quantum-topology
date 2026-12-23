/-
The canonical insertion of relabelled banded surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelSquare
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandShape

/-!
# Relabelled banded surfaces

A renaming of the vertices and circles of a banded surface which keeps the order on the rims of
each circle keeps the shapes of the bands, and carries the bands of all circles to those of the
renamed surface.

## Main results

* `TuraevViro.Surfaces.IsBanded.relabel_insertion`: **the insertions correspond.**
-/

universe s w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

section Shape

variable {N N' : ℕ} {J : Type} {col : Fin N → J} {nxt : Equiv.Perm (Fin N)}
  {nxt' : Equiv.Perm (Fin N')} {φ : Fin N → Fin N'} {a : Fin N} {s : LadderShape}
  {o : Fin (s.period + s.period) → Fin (N + N)}

/-- The band of a renamed circle keeps its shape when the renaming keeps the order on it. -/
theorem isShapeOf_map_circle (hφ : Function.Injective φ) (hnxt : ∀ u, φ (nxt u) = nxt' (φ u))
    (hcol : ∀ u, col (nxt u) = col u) (hmono : ∀ u w, col u = col w → u < w → φ u < φ w)
    (h : IsShapeOf s (minimalPeriod (⇑nxt) a) (bandX nxt a) (bandY nxt a) (bandTurn nxt a) o) :
    IsShapeOf s (minimalPeriod (⇑nxt') (φ a)) (bandX nxt' (φ a)) (bandY nxt' (φ a))
      (bandTurn nxt' (φ a)) (rimsMap φ ∘ o) := by
  have hs : Semiconj φ ⇑nxt ⇑nxt' := hnxt
  have hs' : Semiconj φ ⇑nxt.symm ⇑nxt'.symm := fun u =>
    nxt'.injective ((hnxt _).symm.trans (by simp))
  have hp : minimalPeriod (⇑nxt') (φ a) = minimalPeriod (⇑nxt) a :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun l => by
      show (⇑nxt')^[l] (φ a) = φ a ↔ (⇑nxt)^[l] a = a
      rw [← (hs.iterate_right l).eq, hφ.eq_iff]
  have hback : ∀ l, col ((⇑nxt.symm)^[l] a) = col a := fun l => by
    rw [← IsBanded.col_iterate hcol ((⇑nxt.symm)^[l] a) l, (iterate_symm_iterate nxt a l).2]
  have hlt : ∀ u w, col u = col w → (φ u < φ w ↔ u < w) := fun u w he =>
    ⟨fun hlt => lt_of_not_ge fun hge =>
      hge.eq_or_lt.elim (fun e => hlt.ne (congrArg φ e.symm))
        fun hw => hlt.asymm (hmono w u he.symm hw),
      hmono u w he⟩
  have hT : bandTurn nxt' (φ a) = bandTurn nxt a := funext fun l => by
    simp only [bandTurn, ← (hs'.iterate_right _).eq]
    exact decide_eq_decide.2 (hlt _ _ ((hback _).trans (hback _).symm))
  have hX : bandX nxt' (φ a) = rimsMap φ ∘ bandX nxt a := funext fun l => by
    simp only [bandX, rimsMap, Function.comp_apply, Fin.addCases_right]
    rw [(hs'.iterate_right l).eq]
  have hY : bandY nxt' (φ a) = rimsMap φ ∘ bandY nxt a := funext fun l => by
    simp only [bandY, rimsMap, Function.comp_apply, Fin.addCases_left]
    rw [(hs.iterate_right l).eq]
  have hcirc : ∀ i, (∃ u, col u = col a ∧ o i = Fin.castAdd N u) ∨
      ∃ u, col u = col a ∧ o i = Fin.natAdd N u := fun i =>
    (h.mem_circles i).symm.imp
      (fun ⟨l, e⟩ => ⟨_, IsBanded.col_iterate hcol a l, e.symm⟩)
      fun ⟨l, e⟩ => ⟨_, hback l, e.symm⟩
  rw [hp, hX, hY, hT]
  refine ⟨h.period_eq, fun i j hij => ?_, congrArg (rimsMap φ ∘ ·) h.fst_eq,
    congrArg (rimsMap φ ∘ ·) h.snd_eq, h.turn_eq,
    fun i => (h.mem_circles i).imp (fun ⟨l, e⟩ => ⟨l, congrArg (rimsMap φ) e⟩)
      fun ⟨l, e⟩ => ⟨l, congrArg (rimsMap φ) e⟩⟩
  have hoo := h.strictMono hij
  rcases hcirc i with ⟨u, hu, hi⟩ | ⟨u, hu, hi⟩ <;>
    rcases hcirc j with ⟨w, hw, hj⟩ | ⟨w, hw, hj⟩ <;>
    simp only [Function.comp_apply, hi, hj, rimsMap, Fin.addCases_left, Fin.addCases_right] at hoo ⊢
  · exact Fin.lt_def.2 (by
      simpa using Fin.lt_def.1 (hmono u w (hu.trans hw.symm) (Fin.lt_def.2 (by
        simpa using Fin.lt_def.1 hoo))))
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hoo
    omega
  · exact Fin.lt_def.2 (by
      simpa using Fin.lt_def.1 (hmono u w (hu.trans hw.symm) (Fin.lt_def.2 (by
        simpa using Fin.lt_def.1 hoo))))

end Shape

namespace IsBanded

variable {n n' N N' : ℕ} {J J' ι ι' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {K₀' : PreAbstractSimplicialComplex (Fin n')} {P₀' : Set (Fin 3 → Fin n')}
  {gA' gR' : Fin N' → Fin n'} {col' : Fin N' → J'} {nxt' : Equiv.Perm (Fin N')}
  {ρ : Fin n ≃ Fin n'} {φ : Fin N ≃ Fin N'} {f : J ≃ J'}
  (hA : ∀ u, gA' (φ u) = ρ (gA u)) (hB : ∀ u, gR' (φ u) = ρ (gR u))
  (hcol : ∀ u, col' (φ u) = f (col u))

include hA hB in
/-- The rims correspond. -/
theorem addCases_rimsMap (z : Fin (N + N)) :
    (Fin.addCases gR' gA' : Fin (N' + N') → Fin n') (rimsMap φ z) =
      ρ ((Fin.addCases gR gA : Fin (N + N) → Fin n) z) := by
  induction z using Fin.addCases <;>
    simp only [rimsMap, Fin.addCases_left, Fin.addCases_right, Function.comp_apply, hA, hB]

include hA hB hcol in
/-- The intermediate surfaces correspond. -/
theorem mem_bandComplex_image_iff (hK : ∀ s, s.image ρ ∈ K'.faces ↔ s ∈ K.faces)
    (hK₀ : ∀ s, s.image ρ ∈ K₀'.faces ↔ s ∈ K₀.faces) {S : Set J} {S' : Set J'}
    (hS : ∀ j, f j ∈ S' ↔ j ∈ S) (s : Finset (Fin n)) :
    s.image ρ ∈ (bandComplex K' K₀' gA' gR' col' S').faces ↔
      s ∈ (bandComplex K K₀ gA gR col S).faces := by
  have hrim : ∀ j x, IsOnRim gA' gR' col' (f j) (ρ x) ↔ IsOnRim gA gR col j x := fun j x => by
    refine ⟨fun ⟨u', hu, hx⟩ => ?_, fun ⟨u, hu, hx⟩ => ⟨φ u, by rw [hcol, hu],
      hx.imp (fun e => by rw [hA, e]) fun e => by rw [hB, e]⟩⟩
    obtain ⟨u, rfl⟩ := φ.surjective u'
    exact ⟨u, f.injective ((hcol u).symm.trans hu),
      hx.imp (fun e => ρ.injective (e.trans (hA u))) fun e => ρ.injective (e.trans (hB u))⟩
  refine and_congr (hK s) (or_congr (hK₀ s) ⟨fun ⟨j', hj', h⟩ => ?_, fun ⟨j, hj, h⟩ => ?_⟩)
  · obtain ⟨j, rfl⟩ := f.surjective j'
    exact ⟨j, (hS j).1 hj', fun x hx => (hrim j x).1 (h _ (Finset.mem_image_of_mem _ hx))⟩
  · refine ⟨f j, (hS j).2 hj, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hrim j y).2 (h y hy)

variable (h : IsBanded K P K₀ P₀ gA gR col nxt) (h' : IsBanded K' P' K₀' P₀' gA' gR' col' nxt')
  {v : ι → Fin n} {v' : ι' → Fin n'} {mk : J → Fin N} {mk' : J' → Fin N'} {g : ι ≃ ι'}
  (hK : ∀ s, s.image ρ ∈ K'.faces ↔ s ∈ K.faces)
  (hK₀ : ∀ s, s.image ρ ∈ K₀'.faces ↔ s ∈ K₀.faces)
  (hP : ∀ a b c, ![ρ a, ρ b, ρ c] ∈ P' ↔ ![a, b, c] ∈ P)
  (hv : ∀ a, v' (g a) = ρ (v a)) (hmk : ∀ j, mk' (f j) = φ (mk j))

/-- The open discs of two stages. -/
def discMove (g : ι ≃ ι') (f : J ≃ J') {S : Set J} {S' : Set J'} (hS : ∀ j, f j ∈ S' ↔ j ∈ S) :
    ι ⊕ {j : J // j ∉ S} × Bool ≃ ι' ⊕ {j : J' // j ∉ S'} × Bool :=
  g.sumCongr ((f.subtypeEquiv fun j => not_congr (hS j).symm).prodCongr (Equiv.refl Bool))

include h h' hA hB hcol hK hK₀ hP hv hmk in
/-- Closures of corresponding stages are relabellings. -/
theorem isRelabelling_stage {S : Set J} {S' : Set J'} (hS : ∀ j, f j ∈ S' ↔ j ∈ S)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    (U' : DiscClosure (bandComplex K' K₀' gA' gR' col' S')
      (bandOrientation K' P' K₀' gA' gR' col' S') (bandMarked v' gA' gR' mk' S')) :
    IsRelabelling U U' ρ (discMove g f hS) := by
  classical
  have hmem := mem_bandComplex_image_iff hA hB hcol hK hK₀ hS
  have hc := h.isCoherent S
  have hc' := h'.isCoherent S'
  refine isRelabelling_of_iff ⟨hc.rotate, hc.triangle, hc.positive, hc.asymm⟩
    ⟨hc'.rotate, hc'.triangle, hc'.positive, hc'.asymm⟩ ρ _ (fun a b _ => ?_) (fun a b c => ?_)
    fun x => ?_
  · rw [← hmem, Finset.image_insert, Finset.image_singleton]
  · rw [mem_bandOrientation, mem_bandOrientation]
    refine and_congr (hP a b c) ?_
    rw [← hmem, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · rcases x with x | ⟨j, b⟩
    · exact hv x
    · show cond b (gA' (mk' (f j))) (gR' (mk' (f j))) = ρ (cond b (gA (mk j)) (gR (mk j)))
      rw [hmk, hA, hB]
      cases b <;> rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J']
  (hcmk : ∀ j, col (mk j) = j) (hcmk' : ∀ j, col' (mk' j) = j)
  (T : DiscClosure K P v) (T' : DiscClosure K' P' v')
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (U' : DiscClosure (bandComplex K' K₀' gA' gR' col' ∅) (bandOrientation K' P' K₀' gA' gR' col' ∅)
    (bandMarked v' gA' gR' mk' ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  (sh' : J' → LadderShape) (o' : ∀ j, Fin ((sh' j).period + (sh' j).period) → Fin (N' + N'))
  (hsh' : ∀ j, IsShapeOf (sh' j) (minimalPeriod (⇑nxt') (mk' j)) (bandX nxt' (mk' j))
    (bandY nxt' (mk' j)) (bandTurn nxt' (mk' j)) (o' j))

omit [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J'] [IsSpherical C] in
/-- The last stages are renamed as the surfaces. -/
theorem relabel_stage_univ {T : DiscClosure K P v} {T' : DiscClosure K' P' v'} {S : Finset J}
    {S' : Finset J'} [IsEmpty ({j : J // j ∉ (S : Set J)} × Bool)]
    [IsEmpty ({j : J' // j ∉ (S' : Set J')} × Bool)]
    {W : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)}
    {W' : DiscClosure (bandComplex K' K₀' gA' gR' col' S')
      (bandOrientation K' P' K₀' gA' gR' col' S') (bandMarked v' gA' gR' mk' S')}
    (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (RT : IsRelabelling T T' ρ g)
    {E : ι ⊕ {j : J // j ∉ (S : Set J)} × Bool ≃ ι' ⊕ {j : J' // j ∉ (S' : Set J')} × Bool}
    (hRS : IsRelabelling W W' ρ E) (b : IsRelabelling W T (Equiv.refl _) (Equiv.sumEmpty ι _))
    (b' : IsRelabelling W' T' (Equiv.refl _) (Equiv.sumEmpty ι' _))
    (Y : ι' ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool → Center C)
    {Z : ι ⊕ {j : J // j ∉ (S : Set J)} × Bool → Center C}
    {Z' : ι' ⊕ {j : J' // j ∉ (S' : Set J')} × Bool → Center C}
    (hc : Z' ∘ E = Z) (hZ : Z = ((Y ∘ Sum.inl) ∘ g) ∘ Equiv.sumEmpty ι _)
    (hZ' : Z' = (Y ∘ Sum.inl) ∘ Equiv.sumEmpty ι' _) (q : W.space k Z) {q' : W'.space k Z'}
    (hq : hRS.relabel k Z' r (spaceCast k W hc.symm q) = q')
    (hK₁ : K = bandComplex K K₀ gA gR col S) (hP₁ : P = bandOrientation K P K₀ gA gR col S)
    (hK₁' : K' = bandComplex K' K₀' gA' gR' col' S')
    (hP₁' : P' = bandOrientation K' P' K₀' gA' gR' col' S') :
    RT.relabel k (Y ∘ Sum.inl) r (b.relabel k ((Y ∘ Sum.inl) ∘ g) r (spaceCast k W hZ q)) =
      b'.relabel k (Y ∘ Sum.inl) r (spaceCast k W' hZ' q') := by
  subst hZ hZ' hq
  exact IsRelabelling.relabel_square k (Y ∘ Sum.inl) r hdual hK₁ hP₁ hK₁' hP₁' b b' hRS RT hc.symm q

include hA hB hcol hK hK₀ hP hv hmk in
set_option maxHeartbeats 1000000 in
-- the stages of two banded surfaces are compared through their discs
/-- **The bands of all circles of a renamed banded surface** are those of the surface. -/
theorem relabel_insertion (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hnxt : ∀ u, φ (nxt u) = nxt' (φ u)) (hmono : ∀ u w, col u = col w → u < w → φ u < φ w)
    (RT : IsRelabelling T T' ρ g)
    (RU : IsRelabelling U U' ρ (discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl))
    (Y : ι' ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool → Center C)
    (π : ∀ j : J', Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))
    (x : U.space k (Y ∘ discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl)) :
    RT.relabel k (Y ∘ Sum.inl) r
        (h.insertion k r hcmk T U sh o hsh (Y ∘ discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl)
          (fun j => π (f j)) x) =
      h'.insertion k r hcmk' T' U' sh' o' hsh' Y π (RU.relabel k Y r x) := by
  classical
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have : IsEmpty ({j : J' // j ∉ ((Finset.univ : Finset J') : Set J')} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  -- the shapes and the orders
  have hshape : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt') (mk' (f j))) (bandX nxt' (mk' (f j)))
      (bandY nxt' (mk' (f j))) (bandTurn nxt' (mk' (f j))) (rimsMap φ ∘ o j) := fun j => by
    rw [hmk]
    exact isShapeOf_map_circle φ.injective hnxt h.col_nxt hmono (hsh j)
  obtain rfl : sh = fun j => sh' (f j) := funext fun j => (hshape j).eq (hsh' (f j))
  have ho : ∀ j i, o' (f j) i = rimsMap φ (o j i) := fun j i =>
    IsShapeOf.order_eq (hsh' (f j)) (hshape j) rfl i
  let B₁ := h.stages hcmk T (fun j => sh' (f j)) o hsh
  let B := h'.stages hcmk' T' sh' o' hsh'
  let e : Finset J → Finset J' := Finset.map f.toEmbedding
  have he : ∀ (S : Finset J) j, f j ∈ ((e S : Finset J') : Set J') ↔ j ∈ (S : Set J) :=
    fun S j => Finset.mem_map' f.toEmbedding
  let E : ∀ S, B₁.Disc S ≃ B.Disc (e S) := fun S => discMove g f (he S)
  let p : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → ι' ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool :=
    discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl
  have hR : ∀ S, IsRelabelling (B₁.closure S) (B.closure (e S)) ρ (E S) := fun S =>
    isRelabelling_stage hA hB hcol h h' hK hK₀ hP hv hmk (he S) _ _
  have hd : ∀ S, B.disc (e S) ∘ E S = p ∘ B₁.disc S := fun S => funext fun z => by
    rcases z with z | ⟨j, b⟩ <;> rfl
  have hlt : ∀ j (a b : Fin ((sh' (f j)).period + (sh' (f j)).period)),
      ρ ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o j a)) <
          ρ ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o j b)) ↔
        (Fin.addCases gR gA : Fin (N + N) → Fin n) (o j a) <
          (Fin.addCases gR gA : Fin (N + N) → Fin n) (o j b) := fun j a b => by
    rw [← addCases_rimsMap hA hB, ← addCases_rimsMap hA hB, ← ho, ← ho]
    exact ((h'.strictMono.comp (hsh' (f j)).strictMono).lt_iff_lt).trans
      ((h.strictMono.comp (hsh j).strictMono).lt_iff_lt).symm
  let w := ((h.isRelabelling_empty hcmk T U _ o hsh).relabel k
    (Y ∘ discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl) r).symm x
  let z := ((h'.isRelabelling_empty hcmk' T' U' sh' o' hsh').relabel k Y r).symm
    (RU.relabel k Y r x)
  -- the first stages
  have hz : B.family k r Y π (e ∅) z = (hR ∅).relabel k (Y ∘ B.disc (e ∅)) r
      (spaceCast k _ (congrArg (Y ∘ ·) (hd ∅)).symm w) := by
    refine ((LinearMap.congr_fun (B.isStepFamily_family k r Y π).empty z).trans ?_)
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    have hw : (h.isRelabelling_empty hcmk T U _ o hsh).relabel k
        (Y ∘ discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl) r w = x :=
      LinearEquiv.apply_symm_apply _ x
    conv_lhs => rw [← hw]
    exact IsRelabelling.relabel_square k Y r hdual
      (S := B₁.closure ∅) (S₂ := U) (S' := B.closure ∅) (S₂' := U') (e := E ∅)
      (g := discMove g f (S := ∅) (S' := ∅) fun _ => Iff.rfl)
      (eb := Equiv.ofBijective _ (h.bijective_disc_empty hcmk T _ o hsh))
      (eb' := Equiv.ofBijective _ (h'.bijective_disc_empty hcmk' T' sh' o' hsh'))
      (by simp [B₁, IsBanded.stages]) (by simp [B₁, IsBanded.stages])
      (by simp [B, IsBanded.stages]) (by simp [B, IsBanded.stages])
      (h.isRelabelling_empty hcmk T U _ o hsh)
      (h'.isRelabelling_empty hcmk' T' U' sh' o' hsh') (hR ∅) RU
      (congrArg (Y ∘ ·) (hd ∅)).symm w
  have key := B₁.family_relabel k r B (f := f) (Pl := fun j => (sh' j).plan)
    (p := p) (σ := ρ) (e := e)
    (fun {S j} hj hm => hj (Finset.mem_coe.1 ((he S j).1 hm)))
    (fun S j => Finset.map_insert _ _ _) (fun j => rfl) (fun j => rfl)
    (fun j z => by
      show (_, _) = (ρ _, ρ _)
      rw [ho, ho, addCases_rimsMap hA hB, addCases_rimsMap hA hB]
      rfl)
    (fun j z => hlt j _ _)
    (fun j => by
      show (gA' (mk' (f j)), gR' (mk' (f j))) = (ρ (gA (mk j)), ρ (gR (mk j)))
      rw [hmk, hA, hB])
    hd Y π hdual hR z w hz Finset.univ
  -- the last stages
  have hlast : ∀ (S' : Finset J') (hS' : S' = Finset.univ) (E' : B₁.Disc Finset.univ ≃ B.Disc S')
      (hRS : IsRelabelling (B₁.closure Finset.univ) (B.closure S') ρ E')
      (hc : (Y ∘ B.disc S') ∘ E' = (Y ∘ p) ∘ B₁.disc Finset.univ)
      (q : B₁.States k (Y ∘ p) Finset.univ),
      hRS.relabel k (Y ∘ B.disc S') r (spaceCast k _ hc.symm q) = B.family k r Y π S' z →
      RT.relabel k (Y ∘ Sum.inl) r
          ((h.isRelabelling_univ T (B₁.closure Finset.univ)).relabel k ((Y ∘ Sum.inl) ∘ g) r
            (spaceCast k _ (h.colours_univ hcmk T _ o hsh (Y ∘ p)) q)) =
        (h'.isRelabelling_univ T' (B.closure Finset.univ)).relabel k (Y ∘ Sum.inl) r
          (spaceCast k _ (h'.colours_univ hcmk' T' sh' o' hsh' Y)
            (B.family k r Y π Finset.univ z)) := by
    rintro S' rfl E' hRS hc q hq
    exact relabel_stage_univ k r hdual RT hRS (h.isRelabelling_univ T _)
      (h'.isRelabelling_univ T' _) Y hc _ _ q hq
      (by rw [Finset.coe_univ, h.bandComplex_univ.1])
      (by rw [Finset.coe_univ, h.bandComplex_univ.2])
      (by rw [Finset.coe_univ, h'.bandComplex_univ.1])
      (by rw [Finset.coe_univ, h'.bandComplex_univ.2])
  have hπ : (fun j => castPairing (y₁ := (Y ∘ p) (B₁.left j)) (y₂ := (Y ∘ p) (B₁.right j)) rfl rfl
      (π (f j))) = fun j => π (f j) := funext fun j =>
    (congrArg (· ≫ π (f j)) (eqToHom_refl _ _)).trans (Category.id_comp _)
  have h₁ := hlast (e Finset.univ) (Finset.map_univ_equiv f) (E Finset.univ)
    (hR Finset.univ) (congrArg (Y ∘ ·) (hd Finset.univ))
    (B₁.family k r (Y ∘ p) (fun j => π (f j)) Finset.univ w)
    (Eq.trans (congrArg (fun π₁ => (hR Finset.univ).relabel k (Y ∘ B.disc (e Finset.univ)) r
      (spaceCast k _ (congrArg (Y ∘ ·) (hd Finset.univ)).symm
        (B₁.family k r (Y ∘ p) π₁ Finset.univ w))) hπ.symm) key)
  simp only [insertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact h₁

end IsBanded

end TuraevViro.Surfaces
