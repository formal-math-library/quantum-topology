/-
Banded surfaces moved along relabellings, and the parts of nested glued pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.PartFree

/-!
# Nested glued pieces

A relabelling keeps the orientations, and a banded surface is pulled back along an increasing
bijection of vertices.  The successor of a piece glued from two is the one of its incoming piece,
and the two unions of the groupings of three surfaces meet in the union of the three.

## Main results

* `Piece.IsPrismPiece.inSuccessor_eq_left`: the successor of a glued piece.
* `TuraevViro.Surfaces.IsBanded.of_equiv`: **a banded surface pulled back.**
* `TuraevViro.Surfaces.imageUnion_inter_iff`: **the two groupings meet in the three surfaces.**
-/

open Set Function BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- **A relabelling keeps the orientations** of the triangles. -/
theorem IsRelabelling.mem_orientation_iff {n n' : ℕ} {ι ι' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (h : IsRelabelling S S' σ e) (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P')
    (hfaces : ∀ s, s.image σ ∈ K'.faces ↔ s ∈ K.faces) (a b c : Fin n) :
    ![σ a, σ b, σ c] ∈ P' ↔ ![a, b, c] ∈ P := by
  have fwd : ∀ a b c, ![a, b, c] ∈ P → ![σ a, σ b, σ c] ∈ P' := fun a b c hp => by
    obtain ⟨hab, -, -, hf⟩ := hP.triangle _ _ _ hp
    let d : K.Dart :=
      ⟨(a, b), hab, (K.isRelLowerSet_faces hf).2 (by simp [Finset.insert_subset_iff]) (by simp)⟩
    obtain ⟨⟨t, ht, -⟩, hnext⟩ := side_of_mem hP S (d := d) hp
    obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
    have hd : S'.face (h.mapDart d) = Sum.inl t' := by
      rw [← h.mapFaceFun_face, ht, ht']
    obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 fun hfree => by
      obtain ⟨j, hj⟩ := (isFree_iff hP' S' (h.mapDart d)).1 hfree
      exact Sum.inl_ne_inr (hd.symm.trans hj)
    obtain ⟨-, hnext'⟩ := side_of_mem hP' S' hc'
    have key := congrArg Subtype.val (h.mapDart_next d)
    have hnext₁ : ((S.toMap.rot⁻¹ * S.toMap.flip) d).1 = (b, c) := hnext
    have hnext₂ : ((S'.toMap.rot⁻¹ * S'.toMap.flip) (h.mapDart d)).1 = (σ b, c') := hnext'
    have e : (σ b, σ c) = (σ b, c') := by
      rw [← hnext₂, ← key]
      show _ = (σ ((S.toMap.rot⁻¹ * S.toMap.flip) d).1.1, σ ((S.toMap.rot⁻¹ * S.toMap.flip) d).1.2)
      rw [hnext₁]
    obtain rfl := congrArg Prod.snd e
    exact hc'
  refine ⟨fun hp => ?_, fwd a b c⟩
  obtain ⟨hab, hac, hbc, hf⟩ := hP'.triangle _ _ _ hp
  refine (hP.positive a b c (ne_of_apply_ne σ hab) (ne_of_apply_ne σ hac) (ne_of_apply_ne σ hbc)
    ((hfaces _).1 (by simpa using hf))).resolve_right fun hq => ?_
  exact hP'.asymm _ _ _ hp (fwd a c b hq)

end ShortProofs.TuraevViroExtended.Pieces

namespace TuraevViro.Surfaces

variable {n n' N : ℕ} {J : Type}

open Classical in
/-- **A banded surface pulled back** along an increasing bijection of vertices. -/
theorem IsBanded.of_equiv {K K₀ : PreAbstractSimplicialComplex (Fin n)}
    {P P₀ : Set (Fin 3 → Fin n)} {K' K₀' : PreAbstractSimplicialComplex (Fin n')}
    {P' P₀' : Set (Fin 3 → Fin n')} {gA gR : Fin N → Fin n} {gA' gR' : Fin N → Fin n'}
    {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} {ρ : Fin n ≃ Fin n'} (hρ : StrictMono ρ)
    (h : IsBanded K' P' K₀' P₀' gA' gR' col nxt)
    (hK : ∀ s, s.image ρ ∈ K'.faces ↔ s ∈ K.faces)
    (hK₀ : ∀ s, s.image ρ ∈ K₀'.faces ↔ s ∈ K₀.faces)
    (hP : ∀ a b c, ![ρ a, ρ b, ρ c] ∈ P' ↔ ![a, b, c] ∈ P)
    (hP₀ : ∀ a b c, ![ρ a, ρ b, ρ c] ∈ P₀' ↔ ![a, b, c] ∈ P₀)
    (hA : ∀ u, gA' u = ρ (gA u)) (hR : ∀ u, gR' u = ρ (gR u)) :
    IsBanded K P K₀ P₀ gA gR col nxt := by
  obtain rfl : gA' = ρ ∘ gA := funext hA
  obtain rfl : gR' = ρ ∘ gR := funext hR
  have hsymm : ∀ s : Finset (Fin n'), (s.image ρ.symm).image ρ = s := fun s => by
    rw [Finset.image_image, ρ.self_comp_symm, Finset.image_id]
  have hback : ∀ s : Finset (Fin n), (s.image ρ).image ρ.symm = s := fun s => by
    rw [Finset.image_image, ρ.symm_comp_self, Finset.image_id]
  have coh : ∀ (L : PreAbstractSimplicialComplex (Fin n)) (Q : Set (Fin 3 → Fin n))
      (L' : PreAbstractSimplicialComplex (Fin n')) (Q' : Set (Fin 3 → Fin n')),
      IsCoherent L' Q' → (∀ s, s.image ρ ∈ L'.faces ↔ s ∈ L.faces) →
      (∀ a b c, ![ρ a, ρ b, ρ c] ∈ Q' ↔ ![a, b, c] ∈ Q) → IsCoherent L Q :=
    fun L Q L' Q' hc hL hQ => IsCoherent.of_starMaps
      (fun a b c hq => (hL _).1 (by simpa using (hc.triangle _ _ _ ((hQ a b c).2 hq)).2.2.2))
      fun x => ⟨n', L', Q', ρ.symm, ρ x, hc,
        { injective := ρ.symm.injective
          mem := fun s hs _ => (hL _).1 (by rwa [hsymm])
          exists_mem := fun s hs _ => ⟨s.image ρ, (hL s).2 hs, hback s⟩
          orientation := fun a b c _ => by simpa using (hQ (ρ.symm a) (ρ.symm b) (ρ.symm c)).symm },
        ρ.symm_apply_apply x⟩
  have hmap : ∀ (L : PreAbstractSimplicialComplex (Fin n))
      (L' : PreAbstractSimplicialComplex (Fin n')),
      (∀ s, s.image ρ ∈ L'.faces ↔ s ∈ L.faces) → ∀ (a b : Fin n),
      {ρ a, ρ b} ∈ L'.faces → {a, b} ∈ L.faces :=
    fun L L' hL a b he => (hL _).1 (by simpa using he)
  exact {
    coherent := coh K P K' P' h.coherent hK hP
    coherent₀ := coh K₀ P₀ K₀' P₀' h.coherent₀ hK₀ hP₀
    le := fun s hs => (hK s).1 (h.le _ ((hK₀ s).2 hs))
    orientation := fun a b c hp => (hP a b c).1 (h.orientation _ _ _ ((hP₀ a b c).2 hp))
    strictMono := fun x y hxy => hρ.lt_iff_lt.1 (by
      have hcomp : ∀ z, ρ ((Fin.addCases gR gA : Fin (N + N) → Fin n) z) =
          (Fin.addCases (ρ ∘ gR) (ρ ∘ gA) : Fin (N + N) → Fin n') z := fun z => by
        induction z using Fin.addCases with
        | left i => simp only [Fin.addCases_left, Function.comp_apply]
        | right i => simp only [Fin.addCases_right, Function.comp_apply]
      rw [hcomp, hcomp]
      exact h.strictMono hxy)
    apart := fun s hs u w hu hw => h.apart _ ((hK₀ s).2 hs) u w
      (Finset.mem_image_of_mem ρ hu) (Finset.mem_image_of_mem ρ hw)
    split := fun s hs => (h.split _ ((hK s).2 hs)).imp (hK₀ s).1 fun ⟨j, hj⟩ => ⟨j, fun x hx => by
      obtain ⟨u, hu, hx'⟩ := hj _ (Finset.mem_image_of_mem ρ hx)
      exact ⟨u, hu, hx'.imp (fun e => ρ.injective e) fun e => ρ.injective e⟩⟩
    col_nxt := h.col_nxt
    connected := h.connected
    free_next := fun u => by
      obtain ⟨d, hd, hd₁⟩ := h.free_next u
      obtain ⟨⟨a, b⟩, hne, hf⟩ := d
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd₁
      exact ⟨⟨(gR u, gR (nxt u)), fun e => hne (congrArg ρ e), hmap _ _ hK₀ _ _ hf⟩,
        fun c hc => hd (ρ c) ((hP₀ _ _ _).2 hc), rfl⟩
    edge := fun u => hmap _ _ hK₀ _ _ (h.edge u)
    square := fun u => ⟨(hK _).1 (by simpa using (h.square u).1),
      (hK _).1 (by simpa using (h.square u).2)⟩
    square_cases := fun a b c hab hac hbc hf hno => by
      obtain ⟨u, hu⟩ := h.square_cases (ρ a) (ρ b) (ρ c) (ρ.injective.ne hab)
        (ρ.injective.ne hac) (ρ.injective.ne hbc) (by simpa using (hK _).2 hf)
        (fun he => hno ((hK₀ _).1 (by simpa using he)))
      exact ⟨u, hu.imp (fun e => Finset.image_injective ρ.injective (by simpa using e))
        fun e => Finset.image_injective ρ.injective (by simpa using e)⟩
    free_off := fun d hd u => by
      have hfree : IsFree P' (⟨(ρ d.1.1, ρ d.1.2), ρ.injective.ne d.2.1,
          by simpa using (hK _).2 d.2.2⟩ : K'.Dart) := fun c hc => by
        obtain ⟨c, rfl⟩ := ρ.surjective c
        exact hd c ((hP _ _ _).1 hc)
      exact ⟨fun e => (h.free_off _ hfree u).1 (congrArg ρ e),
        fun e => (h.free_off _ hfree u).2 (congrArg ρ e)⟩ }

open Classical in
/-- **The two groupings of three surfaces meet in the three surfaces.** -/
theorem imageUnion_inter_iff {nP nQ nS n₁ n₂ m : ℕ} {KP : PreAbstractSimplicialComplex (Fin nP)}
    {KQ : PreAbstractSimplicialComplex (Fin nQ)} {KS : PreAbstractSimplicialComplex (Fin nS)}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
    {p : Fin nP → Fin n₁} {q₁ : Fin nQ → Fin n₁} {q₂ : Fin nQ → Fin n₂} {s₂ : Fin nS → Fin n₂}
    {a : Fin n₁ → Fin m} {b : Fin n₂ → Fin m} (hp : ∀ t ∈ KP.faces, t.image p ∈ K₁.faces)
    (hq₁ : ∀ t ∈ KQ.faces, t.image q₁ ∈ K₁.faces) (hq₂ : ∀ t ∈ KQ.faces, t.image q₂ ∈ K₂.faces)
    (hs₂ : ∀ t ∈ KS.faces, t.image s₂ ∈ K₂.faces) (hq : b ∘ q₂ = a ∘ q₁)
    (hcov : ∀ x, (∃ y, p y = x) ∨ ∃ y, q₁ y = x) (hnot : ∀ y z, a (p y) ≠ b z)
    (hfull : ∀ w, w.image q₁ ∈ K₁.faces → w ∈ KQ.faces) (s : Finset (Fin m)) :
    s ∈ (imageUnion KP K₂ (a ∘ p) b).faces ∧ s ∈ (imageUnion K₁ KS a (b ∘ s₂)).faces ↔
      (∃ t ∈ KP.faces, t.image (a ∘ p) = s) ∨ (∃ t ∈ KQ.faces, t.image (a ∘ q₁) = s) ∨
        ∃ t ∈ KS.faces, t.image (b ∘ s₂) = s := by
  constructor
  · rintro ⟨⟨x, hx, hxs⟩ | ⟨u, -, hus⟩, h₂⟩
    · exact Or.inl ⟨x, hx, hxs⟩
    rcases h₂ with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · refine Or.inr (Or.inl ?_)
      have hall : ∀ x ∈ t, ∃ y, q₁ y = x := fun x hx => (hcov x).resolve_left fun ⟨y, hy⟩ => by
        obtain ⟨z, -, hz⟩ :=
          Finset.mem_image.1 ((hts.trans hus.symm).subset (Finset.mem_image_of_mem a hx))
        exact hnot y z ((congrArg a hy).trans hz.symm)
      have hw : (Finset.univ.filter fun y => q₁ y ∈ t).image q₁ = t := Finset.ext fun x => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ?_⟩
        obtain ⟨y, rfl⟩ := hall x hx
        exact ⟨y, hx, rfl⟩
      exact ⟨_, hfull _ (hw ▸ ht), by rw [← Finset.image_image, hw, hts]⟩
    · exact Or.inr (Or.inr ⟨t, ht, hts⟩)
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl ⟨t, ht, rfl⟩, Or.inl ⟨_, hp t ht, Finset.image_image⟩⟩
    · refine ⟨Or.inr ⟨_, hq₂ t ht, ?_⟩, Or.inl ⟨_, hq₁ t ht, Finset.image_image⟩⟩
      rw [Finset.image_image, hq]
    · exact ⟨Or.inr ⟨_, hs₂ t ht, Finset.image_image⟩, Or.inr ⟨t, ht, rfl⟩⟩

end TuraevViro.Surfaces

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L}
  {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {jP : f.carrier → h.carrier}
  {jQ : g.carrier → h.carrier} {jT : PrismSpace 1 N.carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)

open Classical in
include hR hG₁ hG₂ hjP in
/-- **A glued piece follows its first piece** along its incoming curve. -/
theorem inSuccessor_eq_left : R.inSuccessor = P.inSuccessor := by
  refine R.isRim_inVertex.successor_unique R.isCoherent_surface R.free_inSuccessor fun u => ?_
  obtain ⟨d, hd, hd₁⟩ := P.free_inSuccessor u
  have hb := hR.banded_inSuccessor hG₁ hG₂ hjP
  obtain ⟨e, he, he₁⟩ := exists_free_right
    (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
      (hR.orderings_of_isGluing hG₁ hG₂ hjP).2 hb).choose_spec
    (hb.isCoherent ∅) P.isCoherent_surface hd
  rw [hd₁] at he₁
  have hoff : ∀ w, e.1.1 ≠ (P.surfaceMap R gA ∘ P.outVertex) w ∧
      e.1.1 ≠ (Q.surfaceMap R gR ∘ Q.inVertex) w := fun w => by
    rw [he₁]
    exact ⟨fun e => P.inVertex_ne_outVertex u w (hR.isPrismGlued.strictMono_left.injective e),
      fun e => (hR.isPrismGlued.lt (P.inVertex u) (Q.inVertex w)).ne e.symm⟩
  refine ⟨⟨e.1, e.2.1, e.2.2.1⟩, hb.isFree_whole he hoff, ?_⟩
  show e.1 = _
  rw [he₁, hR.inVertex_eq, hR.inVertex_eq]

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

end
