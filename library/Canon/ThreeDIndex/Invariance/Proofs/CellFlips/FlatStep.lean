/-
A flat member of a cell as the inserted flip.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Models
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.SolidStep
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient

/-!
# The inserted flat tetrahedron

When the trace of a triangulation on a facet changes by one flip, the layout with the flip
inserted has the same tetrahedra and mates as the system in which the flat quadrilateral is one
further member of the cell and the flips stay.

## Main definitions

* `SpineCalculus.CellFlips.replaceNode`, `bottomNode`, `topNode`: the correspondence.

## Main results

* `SpineCalculus.CellFlips.IsNodeModel.map`: models are carried along correspondences.
* `SpineCalculus.CellFlips.isNodeModel_bottomNode`, `isNodeModel_topNode`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical Pointwise

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]

/-- The owners after a flip is put first. -/
theorem owner_cons {q q' : ℕ → Fin 4 → ι} (hs : ∀ j, q' (j + 1) = q j) (k : ℕ) (t : Finset ι) :
    owner q' (k + 1) t =
      match owner q k t with
      | some i => some (i + 1)
      | none => if t ∈ newPair (q' 0) then some 0 else none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [owner, hs k, ih]
    by_cases hm : t ∈ newPair (q k) <;> simp [owner, hm]

/-- The owners depend on the earlier flips only. -/
theorem owner_congr {q q' : ℕ → Fin 4 → ι} {k : ℕ} (hs : ∀ j < k, q' j = q j) (t : Finset ι) :
    owner q' k t = owner q k t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [owner, owner, hs k k.lt_succ_self, ih fun j hj => hs j (by omega)]

variable (G) in
/-- The translates of `a` go to those of `b`, the others by `rest`. -/
def replaceNode (a b : Node ι) (rest : Node ι → Node ι) (u : Node ι) : Node ι :=
  if e : ∃ g : G, moveNode g a = u then moveNode e.choose b else rest u

section Replace

variable {a b u : Node ι} {rest : Node ι → Node ι}
  (hfree : ∀ g g' : G, moveNode g a = moveNode g' a → g = g')

include hfree in
/-- The translates of the first node. -/
theorem replaceNode_move (g : G) : replaceNode G a b rest (moveNode g a) = moveNode g b := by
  rw [replaceNode, dif_pos ⟨g, rfl⟩,
    hfree _ g (⟨g, rfl⟩ : ∃ g' : G, moveNode g' a = moveNode g a).choose_spec]

/-- The other nodes. -/
theorem replaceNode_of_ne (h : ∀ g : G, moveNode g a ≠ u) : replaceNode G a b rest u = rest u :=
  dif_neg (not_exists.2 h)

include hfree in
/-- The correspondence commutes with the group. -/
theorem replaceNode_equivariant (g : G) (hrest : rest (moveNode g u) = moveNode g (rest u)) :
    replaceNode G a b rest (moveNode g u) = moveNode g (replaceNode G a b rest u) := by
  by_cases e : ∃ g' : G, moveNode g' a = u
  · obtain ⟨g', rfl⟩ := e
    rw [← moveNode_mul, replaceNode_move hfree, replaceNode_move hfree, moveNode_mul]
  · rw [replaceNode_of_ne (not_exists.1 e), replaceNode_of_ne fun g' h => e ⟨g⁻¹ * g', by
      rw [moveNode_mul, h, ← moveNode_mul, inv_mul_cancel, moveNode_one]⟩, hrest]

end Replace

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {D : Development T G ι}
  {node : T.Tet → Node ι}

/-- **Models are carried along correspondences of systems.** -/
theorem IsNodeModel.map {ok ok' : Node ι → Prop} {vs vs' : Node ι → Finset ι}
    {R R' : Node ι → Node ι → Finset ι → Prop} (hM : IsNodeModel D node ok vs R)
    (hmove : ∀ (g : G) u, ok u → ok (moveNode g u)) {ψ : Node ι → Node ι}
    (hok : ∀ u, ok u → ok' (ψ u) ∧ vs' (ψ u) = vs u)
    (hequiv : ∀ (g : G) u, ok u → ψ (moveNode g u) = moveNode g (ψ u))
    (hinj : ∀ u v, ok u → ok v → ψ u = ψ v → u = v) (hsurj : ∀ w, ok' w → ∃ u, ok u ∧ ψ u = w)
    (hrel : ∀ u v t, ok u → ok v → R u v t → R' (ψ u) (ψ v) t) :
    IsNodeModel D (ψ ∘ node) ok' vs' R' where
  injective := hM.injective
  ok_node t := (hok _ (hM.ok_node t)).1
  verts t := (hok _ (hM.ok_node t)).2.trans (hM.verts t)
  existsUnique w hw := by
    obtain ⟨u, hu, rfl⟩ := hsurj w hw
    obtain ⟨z, hz, huniq⟩ := hM.existsUnique u hu
    refine ⟨z, ?_, fun y hy => huniq y (hinj _ _ (hmove _ _ (hM.ok_node _)) hu ?_)⟩
    · show moveNode z.1 (ψ (node z.2)) = ψ u
      rw [← hequiv _ _ (hM.ok_node _), hz]
    · rw [hequiv _ _ (hM.ok_node _)]
      exact hy
  mate t b := by
    have := hrel _ _ _ (hM.ok_node t) (hmove _ _ (hM.ok_node _)) (hM.mate t b)
    rwa [hequiv _ _ (hM.ok_node _)] at this

variable {S : Sites ι} (ρ : S.Action G)

variable (G) in
/-- The flat member goes to the first flip, the later ones move up. -/
def bottomNode (A Q F₀ : Finset ι) : Node ι → Node ι :=
  replaceNode G (.inl (A, Q)) (.inr (F₀, 0))
    (Sum.map id fun p => if ∃ g : G, F₀.image (g • ·) = p.1 then (p.1, p.2 + 1) else p)

variable (G) in
/-- The flat member goes to the last flip. -/
def topNode (L : Layout ι) (A Q F₀ : Finset ι) : Node ι → Node ι :=
  replaceNode G (.inl (A, Q)) (.inr (F₀, L.len F₀)) id

variable {L : Layout ι} {tri' tri₁ : Finset ι → Finset (Finset ι)} {A F₀ : Finset ι}
  {q : Fin 4 → ι}

/-- The four corners of a flip are dependent. -/
theorem not_linearIndepOn_quadSet {V : Type*} [AddCommGroup V] [Module ℝ V]
    {w : ι → V} {T T' : Finset (Finset ι)} (hf : IsFlip w T T' q) :
    ¬LinearIndepOn ℝ w (quadSet q : Set ι) := fun h => by
  obtain ⟨α, β, γ, -, -, -, hr⟩ := hf.ratio
  have hli : LinearIndependent ℝ (w ∘ q) :=
    h.linearIndependent.comp (fun i => (⟨q i, by simp [quadSet]⟩ : (quadSet q : Set ι)))
      fun i j e => hf.injective (congrArg Subtype.val e)
  have := Fintype.linearIndependent_iff.1 hli ![α, -β, γ, -1]
    (by simp [Fin.sum_univ_four, hr]; abel) 3
  simp at this

/-- A triangle of the quadrilateral is in the old or in the new pair. -/
theorem mem_pair_of_subset_quadSet {t : Finset ι} (hq : Function.Injective q) (ht : t ⊆ quadSet q)
    (h3 : t.card = 3) : t ∈ oldPair q ∪ newPair q := by
  obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 fun h : quadSet q ⊆ t => by
    have := Finset.card_le_card h
    rw [quadSet, Finset.card_image_of_injective _ hq, h3, Finset.card_univ,
      Fintype.card_fin] at this
    omega
  have he : t = (quadSet q).erase x := Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.2 ⟨ht, hxt⟩) (by
      rw [Finset.card_erase_of_mem hx, quadSet, Finset.card_image_of_injective _ hq, h3,
        Finset.card_univ, Fintype.card_fin])
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  have h : ∀ i : Fin 4, Finset.univ.erase i =
      (![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] : Fin 4 → Finset (Fin 4)) i := by decide
  rw [quadSet, ← Finset.image_erase hq, h] at he
  subst he
  fin_cases i <;> simp [oldPair, newPair, Finset.image_insert]

variable (hL : IsLayout S L) (hE : L.IsEquivariant ρ) (hA : IsCellSet S A)
  (hF₀ : IsTwoCell S F₀)
  (htri₁ : ∀ B, IsCellSet S B → ∀ s, s ∈ tri₁ B ↔
    s ∈ tri' B ∨ ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s)

include ρ hA in
/-- Only the identity fixes the flat member. -/
theorem moveNode_quad_injective (g g' : G)
    (h : moveNode g (.inl (A, quadSet q) : Node ι) = moveNode g' (.inl (A, quadSet q))) :
    g = g' := by
  simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at h
  refine (inv_mul_eq_one.1 (ρ.eq_one_of_smul_eq (A := A) (by linarith [hA.four_le_card]) ?_))
  rw [mul_smul, Finset.smul_finset_def (a := g'), ← h.1, ← Finset.smul_finset_def, inv_smul_smul]

include hL hE hA hF₀ htri₁

/-- **The first flip as a member of the cell below.** -/
theorem isNodeModel_bottomNode (hAF : L.below F₀ = A)
    (hL' : IsLayout S (insertBottom (S := S) (G := G) L tri' F₀ q))
    (hE' : (insertBottom (S := S) (G := G) L tri' F₀ q).IsEquivariant ρ)
    (hmove : ∀ (g : G) u, ({L with tri := tri₁} : Layout ι).IsTet S u →
      ({L with tri := tri₁} : Layout ι).IsTet S (moveNode g u))
    (hM : IsNodeModel D node (({L with tri := tri₁} : Layout ι).IsTet S)
      ({L with tri := tri₁} : Layout ι).verts (({L with tri := tri₁} : Layout ι).Mate S)) :
    IsNodeModel D (bottomNode G A (quadSet q) F₀ ∘ node)
      ((insertBottom (S := S) (G := G) L tri' F₀ q).IsTet S)
      (insertBottom (S := S) (G := G) L tri' F₀ q).verts
      ((insertBottom (S := S) (G := G) L tri' F₀ q).Mate S) := by
  set L' := insertBottom (S := S) (G := G) L tri' F₀ q with hL'def
  set L₁ : Layout ι := {L with tri := tri₁}
  have hfree := moveNode_quad_injective ρ (q := q) hA
  have hlen : ∀ F, L'.len F = if ∃ g : G, F₀.image (g • ·) = F then L.len F + 1 else L.len F :=
    fun F => rfl
  have hsucc : ∀ F, (∃ g : G, F₀.image (g • ·) = F) → ∀ j, L'.flip F (j + 1) = L.flip F j :=
    fun F e j => if_pos e
  have hoff : ∀ F, (¬∃ g : G, F₀.image (g • ·) = F) →
      L'.flip F = L.flip F ∧ L'.stage F = L.stage F := fun F e =>
    ⟨funext fun j => by cases j <;> simp [hL'def, insertBottom, e],
      funext fun j => by cases j <;> simp [hL'def, insertBottom, e]⟩
  have hzero : L'.flip F₀ 0 = q := by
    have e : ∃ g : G, F₀.image (g • ·) = F₀ := ⟨1, by simp⟩
    show (if e : ∃ g : G, F₀.image (g • ·) = F₀ then fun i => e.choose • q i else L.flip F₀ 0) = q
    rw [dif_pos e, eq_of_image_eq ρ hF₀ (g' := 1) (e.choose_spec.trans (by simp))]
    simp
  -- a translate of the flat member on a triangle of a two-dimensional cell
  have hflat : ∀ {F t} (g : G), IsTwoCell S F → F ⊆ A.image (g • ·) → t ⊆ F → t.card = 3 →
      t ⊆ (quadSet q).image (g • ·) → LinearIndepOn ℝ S.site (t : Set ι) →
      F = F₀.image (g • ·) ∧ t ∈ oldPair (L'.flip F 0) ∪ newPair (L'.flip F 0) ∧ 0 < L'.len F := by
    intro F t g hF hFB htF h3 htq hi
    have hgF := isTwoCell_image ρ hF₀ g
    have hpos : 0 < L'.len (F₀.image (g • ·)) := by rw [hlen, if_pos ⟨g, rfl⟩]; omega
    have hflip : L'.flip (F₀.image (g • ·)) 0 = fun i => g • q i :=
      funext fun i => by rw [(hE'.twoCell g F₀ hF₀).2.2.2.1 0 i, hzero]
    have hq' : quadSet (L'.flip (F₀.image (g • ·)) 0) = (quadSet q).image (g • ·) := by
      rw [hflip]; simp [quadSet, Finset.image_image, Function.comp_def]
    have he : F = F₀.image (g • ·) := hL.twoCell_unique hF hgF (isCellSet_image ρ hA g).1 hFB
      (Finset.image_subset_image (hAF ▸ (hL.twoCell_spec hF₀).1)) htF
      (htq.trans (hq' ▸ (hL'.isFlipSequence hgF).quadSet_subset hpos)) hi h3
    subst he
    exact ⟨rfl, mem_pair_of_subset_quadSet (hL'.isFlip _ hgF 0 hpos).injective (hq'.symm ▸ htq) h3,
      hpos⟩
  -- carriers
  have carrier : ∀ {F k t u}, IsTwoCell S F → k ≤ L.len F → t ∈ L.stage F k →
      L₁.IsCarrier F k t u →
      ((∃ g : G, F₀.image (g • ·) = F) →
        L'.IsCarrier F (k + 1) t (bottomNode G A (quadSet q) F₀ u)) ∧
      ((¬∃ g : G, F₀.image (g • ·) = F) →
        L'.IsCarrier F k t (bottomNode G A (quadSet q) F₀ u)) := by
    intro F k t u hF hk ht hu
    obtain ⟨htF, hi, h3⟩ := hL.stage_spec hF hk ht
    rw [Layout.IsCarrier.eq_def] at hu
    cases ho : owner (L.flip F) k t with
    | some j =>
      change (match owner (L.flip F) k t with | none => _ | some j => _) at hu
      rw [ho] at hu
      subst hu
      rw [bottomNode, replaceNode_of_ne (fun g => by simp [moveNode]), Layout.IsCarrier.eq_def,
        Layout.IsCarrier.eq_def]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [owner_cons (fun j => hsucc F e j), ho]
        simp [e]
      · rw [(hoff F e).1, ho]
        simp [e]
    | none =>
      change (match owner (L.flip F) k t with | none => _ | some j => _) at hu
      rw [ho] at hu
      obtain ⟨s, hs, hts, rfl⟩ := hu
      have ht0 : t ∈ L.stage F 0 := by
        by_contra hn
        obtain ⟨j, -, hj⟩ := (hL.isFlipSequence hF).owner_of_notMem (Nat.zero_le k) hk hn ht
        rw [ho] at hj
        exact absurd hj (by simp)
      by_cases hq : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = .inl (L.below F, s)
      · obtain ⟨g, hg⟩ := hq
        simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, hmem, hpos⟩ := hflat g hF (hg.1 ▸ (hL.twoCell_spec hF).1) htF h3
          (hg.2 ▸ hts) hi
        have hnew : t ∈ newPair (L'.flip (F₀.image (g • ·)) 0) := by
          refine (Finset.mem_union.1 hmem).resolve_left fun hold => ?_
          have hf := (hL'.isFlip _ hF 0 hpos).eq_union
          have h1 : t ∈ L'.stage (F₀.image (g • ·)) 1 := by
            show t ∈ ite _ _ _
            rwa [if_pos ⟨g, rfl⟩]
          rw [hf, Finset.mem_union, Finset.mem_sdiff] at h1
          rcases h1 with ⟨-, h'⟩ | h'
          · exact h' hold
          · exact ((hL'.isFlipSequence hF).mem_newPair hpos h').2
              ((hL'.isFlip _ hF 0 hpos).old_subset hold)
        refine ⟨fun e => ?_, fun e => absurd ⟨g, rfl⟩ e⟩
        rw [Layout.IsCarrier.eq_def, owner_cons (fun j => hsucc _ e j), ho]
        simp only [if_pos hnew]
        rw [show (Sum.inl (L.below (F₀.image (g • ·)), s) : Node ι) =
          moveNode g (.inl (A, quadSet q)) by simp [moveNode, hg.1, hg.2],
          bottomNode, replaceNode_move hfree]
        rfl
      · rw [bottomNode, replaceNode_of_ne (not_exists.1 hq)]
        have hs' : s ∈ tri' (L.below F) := ((htri₁ _ (hL.cells F hF).1 s).1 hs).resolve_right
          fun ⟨g, h1, h2⟩ => hq ⟨g, by simp [moveNode, h1, h2]⟩
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have hpos : 0 < L'.len F := by rw [hlen, if_pos e]; omega
          have hnot : t ∉ newPair (L'.flip F 0) := fun hnew => by
            refine ((hL'.isFlipSequence hF).mem_newPair hpos hnew).2 ?_
            rw [hL'.stage_zero F hF, hL'.mem_faceTrace hF (hL'.cells F hF).1]
            exact ⟨htF, h3, s, hs', hts⟩
          rw [Layout.IsCarrier.eq_def, owner_cons (fun j => hsucc F e j), ho]
          simp only [if_neg hnot]
          exact ⟨s, hs', hts, rfl⟩
        · rw [Layout.IsCarrier.eq_def, (hoff F e).1, ho]
          exact ⟨s, hs', hts, rfl⟩
  refine hM.map hmove ?_ (fun g u hu => replaceNode_equivariant hfree g ?_) ?_ ?_ ?_
  · intro u hu
    by_cases e : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = u
    · obtain ⟨g, rfl⟩ := e
      rw [bottomNode, replaceNode_move hfree]
      refine ⟨⟨isTwoCell_image ρ hF₀ g, ?_⟩, ?_⟩
      · show 0 < L'.len _
        rw [hlen, if_pos ⟨g, rfl⟩]
        omega
      · show quadSet (L'.flip (F₀.image (g • ·)) 0) = (quadSet q).image (g • ·)
        rw [funext ((hE'.twoCell g F₀ hF₀).2.2.2.1 0), hzero]
        simp [quadSet, Finset.image_image, Function.comp_def]
    · rw [bottomNode, replaceNode_of_ne (not_exists.1 e)]
      rcases u with ⟨B, s⟩ | ⟨F, j⟩
      · exact ⟨⟨hu.1, ((htri₁ B hu.1 s).1 hu.2).resolve_right fun ⟨g, h1, h2⟩ =>
          e ⟨g, by simp [moveNode, h1, h2]⟩⟩, rfl⟩
      · obtain ⟨hF, hj⟩ := hu
        change j < L.len F at hj
        by_cases eF : ∃ g : G, F₀.image (g • ·) = F
        · simp only [Sum.map_inr, eF, if_true]
          refine ⟨⟨hF, ?_⟩, ?_⟩
          · rw [hlen, if_pos eF]; omega
          · show quadSet (L'.flip F (j + 1)) = quadSet (L.flip F j)
            rw [hsucc F eF]
        · simp only [Sum.map_inr, eF, if_false]
          refine ⟨⟨hF, ?_⟩, ?_⟩
          · rwa [hlen, if_neg eF]
          · show quadSet (L'.flip F j) = quadSet (L.flip F j)
            rw [(hoff F eF).1]
  · rcases u with ⟨B, s⟩ | ⟨F, j⟩
    · rfl
    · have hiff : (∃ g' : G, F₀.image (g' • ·) = F.image (g • ·)) ↔
          ∃ g' : G, F₀.image (g' • ·) = F := by
        constructor <;> rintro ⟨g', hg'⟩
        · exact ⟨g⁻¹ * g', by
            have := congrArg (Finset.image (g⁻¹ • ·)) hg'
            simpa [Finset.image_image, Function.comp_def, mul_smul] using this⟩
        · exact ⟨g * g', by rw [← hg']; simp [Finset.image_image, Function.comp_def, mul_smul]⟩
      by_cases eF : ∃ g' : G, F₀.image (g' • ·) = F <;> simp [moveNode, hiff, eF]
  · intro u v hu hv he
    by_cases eu : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = u <;>
      by_cases ev : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = v
    · obtain ⟨g, rfl⟩ := eu
      obtain ⟨g', rfl⟩ := ev
      rw [bottomNode, replaceNode_move hfree, replaceNode_move hfree] at he
      simp only [moveNode, Sum.map_inr, Prod.map_apply, Sum.inr.injEq, Prod.mk.injEq] at he
      rw [eq_of_image_eq ρ hF₀ he.1]
    all_goals
      simp only [bottomNode] at he
    · obtain ⟨g, rfl⟩ := eu
      rw [replaceNode_move hfree, replaceNode_of_ne (not_exists.1 ev)] at he
      rcases v with ⟨B, s⟩ | ⟨F, j⟩
      · simp [moveNode] at he
      · by_cases eF : ∃ g' : G, F₀.image (g' • ·) = F
        · simp [moveNode, eF] at he
        · simp [moveNode, eF] at he
          exact absurd ⟨g, he.1⟩ eF
    · obtain ⟨g, rfl⟩ := ev
      rw [replaceNode_move hfree, replaceNode_of_ne (not_exists.1 eu)] at he
      rcases u with ⟨B, s⟩ | ⟨F, j⟩
      · simp [moveNode] at he
      · by_cases eF : ∃ g' : G, F₀.image (g' • ·) = F
        · simp [moveNode, eF] at he
        · simp [moveNode, eF] at he
          exact absurd ⟨g, he.1.symm⟩ eF
    · rw [replaceNode_of_ne (not_exists.1 eu), replaceNode_of_ne (not_exists.1 ev)] at he
      rcases u with ⟨B, s⟩ | ⟨F, j⟩ <;> rcases v with ⟨B', s'⟩ | ⟨F', j'⟩ <;>
        simp only [Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
      · exact congrArg _ he
      · by_cases eF : ∃ g' : G, F₀.image (g' • ·) = F <;>
          by_cases eF' : ∃ g' : G, F₀.image (g' • ·) = F' <;>
            simp only [eF, eF', if_true, if_false, Prod.mk.injEq] at he <;>
            obtain ⟨rfl, he⟩ := he
        all_goals first | contradiction | (congr 2 <;> omega)
  · intro w hw
    rcases w with ⟨B, s⟩ | ⟨F, j⟩
    · refine ⟨.inl (B, s), ⟨hw.1, (htri₁ B hw.1 s).2 (.inl hw.2)⟩, ?_⟩
      rw [bottomNode, replaceNode_of_ne]
      · rfl
      intro g he
      simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hgF := isTwoCell_image ρ hF₀ g
      have hpos : 0 < L'.len (F₀.image (g • ·)) := by rw [hlen, if_pos ⟨g, rfl⟩]; omega
      refine not_linearIndepOn_quadSet (hL'.isFlip _ hgF 0 hpos) ?_
      have hflip : L'.flip (F₀.image (g • ·)) 0 = fun i => g • q i :=
        funext fun i => by rw [(hE'.twoCell g F₀ hF₀).2.2.2.1 0 i, hzero]
      have := (hL'.tri_isTriangulation _ hw.1).indep _ hw.2
      rw [hflip]
      simpa [quadSet, Finset.image_image, Function.comp_def] using this
    · obtain ⟨hF, hj⟩ := hw
      rw [hlen] at hj
      by_cases eF : ∃ g : G, F₀.image (g • ·) = F
      · rw [if_pos eF] at hj
        rcases j with - | j
        · obtain ⟨g, rfl⟩ := eF
          refine ⟨moveNode g (.inl (A, quadSet q)), hmove g _ ⟨hA, (htri₁ A hA _).2
            (.inr ⟨1, by simp, by simp⟩)⟩, ?_⟩
          rw [bottomNode, replaceNode_move hfree]
          rfl
        · refine ⟨.inr (F, j), ⟨hF, Nat.lt_of_succ_lt_succ hj⟩, ?_⟩
          rw [bottomNode, replaceNode_of_ne fun g => by simp [moveNode]]
          simp [eF]
      · rw [if_neg eF] at hj
        refine ⟨.inr (F, j), ⟨hF, hj⟩, ?_⟩
        rw [bottomNode, replaceNode_of_ne fun g => by simp [moveNode]]
        simp [eF]
  · intro u v t _ _ hR
    suffices key : ∀ {u v}, L₁.Glued S u v t → L'.Mate S (bottomNode G A (quadSet q) F₀ u)
        (bottomNode G A (quadSet q) F₀ v) t from
      hR.elim key fun h => (key h).symm
    intro u v hg
    cases hg with
    | @inner B s s' _ hB hs hs' hss hi h3 =>
      have hts : t ⊆ s := hi ▸ Finset.inter_subset_left
      have hts' : t ⊆ s' := hi ▸ Finset.inter_subset_right
      have main : ∀ {s s'}, s ∈ tri₁ B → t ⊆ s → t ⊆ s' → s ≠ s' →
          ∀ g : G, A.image (g • ·) = B → (quadSet q).image (g • ·) = s → s' ∈ tri₁ B →
          L'.Mate S (bottomNode G A (quadSet q) F₀ (.inl (B, s)))
            (bottomNode G A (quadSet q) F₀ (.inl (B, s'))) t := by
        intro s s' _ hts hts' hss g hB' hq hs'
        subst hB' hq
        have hs'q : ∀ g' : G, moveNode g' (.inl (A, quadSet q) : Node ι) ≠
            .inl (A.image (g • ·), s') := fun g' he => by
          have he' := he
          simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he'
          refine hss ?_
          rw [← he'.2]
          congr 1
          funext x
          rw [eq_of_cell_image_eq ρ hA he'.1]
        have hs'mem : s' ∈ tri' (A.image (g • ·)) := ((htri₁ _ hB s').1 hs').resolve_right
          fun ⟨g', h1, h2⟩ => hs'q g' (by simp [moveNode, h1, h2])
        have hgF := isTwoCell_image ρ hF₀ g
        have hpos : 0 < L'.len (F₀.image (g • ·)) := by rw [hlen, if_pos ⟨g, rfl⟩]; omega
        have hflip : L'.flip (F₀.image (g • ·)) 0 = fun i => g • q i :=
          funext fun i => by rw [(hE'.twoCell g F₀ hF₀).2.2.2.1 0 i, hzero]
        have hq' : quadSet (L'.flip (F₀.image (g • ·)) 0) = (quadSet q).image (g • ·) := by
          rw [hflip]; simp [quadSet, Finset.image_image, Function.comp_def]
        have hbel : L'.below (F₀.image (g • ·)) = A.image (g • ·) :=
          (hE.twoCell g F₀ hF₀).1.trans (by rw [hAF])
        have htF : t ⊆ F₀.image (g • ·) :=
          hts.trans (hq' ▸ (hL'.isFlipSequence hgF).quadSet_subset hpos)
        have ht0 : t ∈ L'.stage (F₀.image (g • ·)) 0 := by
          rw [hL'.stage_zero _ hgF, hbel, hL'.mem_faceTrace hgF hB]
          exact ⟨htF, h3, s', hs'mem, hts'⟩
        have hold : t ∈ oldPair (L'.flip (F₀.image (g • ·)) 0) :=
          (Finset.mem_union.1 (mem_pair_of_subset_quadSet
            (hL'.isFlip _ hgF 0 hpos).injective (hq'.symm ▸ hts) h3)).resolve_right
            fun hn => ((hL'.isFlipSequence hgF).mem_newPair hpos hn).2 ht0
        rw [show (Sum.inl (A.image (g • ·), (quadSet q).image (g • ·)) : Node ι) =
          moveNode g (.inl (A, quadSet q)) from rfl, bottomNode, replaceNode_move hfree,
          replaceNode_of_ne hs'q]
        refine .inr (.lay hgF hpos hold ?_)
        rw [Layout.IsCarrier.eq_def]
        exact ⟨s', hbel.symm ▸ hs'mem, hts', by rw [hbel]; rfl⟩
      by_cases eq₁ : ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s
      · obtain ⟨g, h1, h2⟩ := eq₁
        exact main hs hts hts' hss g h1 h2 hs'
      by_cases eq₂ : ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s'
      · obtain ⟨g, h1, h2⟩ := eq₂
        exact (main hs' hts' hts hss.symm g h1 h2 hs).symm
      have hne : ∀ {r}, (¬∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = r) →
          ∀ g : G, moveNode g (.inl (A, quadSet q) : Node ι) ≠ .inl (B, r) := fun e g he => by
        simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
        exact e ⟨g, he⟩
      rw [bottomNode, replaceNode_of_ne (hne eq₁), replaceNode_of_ne (hne eq₂)]
      exact .inl (.inner hB (((htri₁ B hB s).1 hs).resolve_right eq₁)
        (((htri₁ B hB s').1 hs').resolve_right eq₂) hss hi h3)
    | @lay F _ k _ hF hk ht hu =>
      change k < L.len F at hk
      obtain ⟨c1, c2⟩ := carrier hF hk.le ((hL.isFlip F hF k hk).old_subset ht) hu
      rw [show bottomNode G A (quadSet q) F₀ (.inr (F, k)) = Sum.map id
        (fun p => if ∃ g : G, F₀.image (g • ·) = p.1 then (p.1, p.2 + 1) else p) (.inr (F, k)) from
        replaceNode_of_ne fun g => by simp [moveNode]]
      by_cases eF : ∃ g : G, F₀.image (g • ·) = F
      · simp only [Sum.map_inr, eF, if_true]
        exact .inl (.lay hF (by rw [hlen, if_pos eF]; omega) (by rw [hsucc F eF]; exact ht) (c1 eF))
      · simp only [Sum.map_inr, eF, if_false]
        exact .inl (.lay hF (by rwa [hlen, if_neg eF]) (by rw [(hoff F eF).1]; exact ht) (c2 eF))
    | @cap F _ s _ hF ht hu hs hts =>
      change t ∈ L.stage F (L.len F) at ht
      obtain ⟨htF, hi, h3⟩ := hL.stage_spec hF le_rfl ht
      obtain ⟨c1, c2⟩ := carrier hF le_rfl ht hu
      have hq : ∀ g : G, moveNode g (.inl (A, quadSet q) : Node ι) ≠ .inl (L.above F, s) := by
        intro g he
        simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -, -⟩ := hflat g hF (he.1 ▸ (hL.twoCell_spec hF).2.1) htF h3 (he.2 ▸ hts) hi
        exact (hL.cells _ hF).2.2.1 ((hE.twoCell g F₀ hF₀).1.trans (by rw [hAF]; exact he.1))
      rw [show bottomNode G A (quadSet q) F₀ (.inl ((L₁).above F, s)) = .inl (L.above F, s) from
        replaceNode_of_ne hq]
      have hs' : s ∈ tri' (L.above F) := ((htri₁ _ (hL.cells F hF).2.1 s).1 hs).resolve_right
        fun ⟨g, h1, h2⟩ => hq g (by simp [moveNode, h1, h2])
      refine .inl (.cap hF ?_ ?_ hs' hts)
      · rw [hL'.stage_len F hF, hL'.mem_faceTrace hF (hL'.cells F hF).2.1]
        exact ⟨htF, h3, s, hs', hts⟩
      · by_cases eF : ∃ g : G, F₀.image (g • ·) = F
        · rw [hlen, if_pos eF]; exact c1 eF
        · rw [hlen, if_neg eF]; exact c2 eF

/-- **The last flip as a member of the cell above.** -/
theorem isNodeModel_topNode (hAF : L.above F₀ = A)
    (hL' : IsLayout S (insertTop (S := S) (G := G) L tri' F₀ q))
    (hmove : ∀ (g : G) u, ({L with tri := tri₁} : Layout ι).IsTet S u →
      ({L with tri := tri₁} : Layout ι).IsTet S (moveNode g u))
    (hM : IsNodeModel D node (({L with tri := tri₁} : Layout ι).IsTet S)
      ({L with tri := tri₁} : Layout ι).verts (({L with tri := tri₁} : Layout ι).Mate S)) :
    IsNodeModel D (topNode G L A (quadSet q) F₀ ∘ node)
      ((insertTop (S := S) (G := G) L tri' F₀ q).IsTet S)
      (insertTop (S := S) (G := G) L tri' F₀ q).verts
      ((insertTop (S := S) (G := G) L tri' F₀ q).Mate S) := by
  set L' := insertTop (S := S) (G := G) L tri' F₀ q with hL'def
  set L₁ : Layout ι := {L with tri := tri₁}
  have hfree := moveNode_quad_injective ρ (q := q) hA
  have hlen : ∀ F, L'.len F = if ∃ g : G, F₀.image (g • ·) = F then L.len F + 1 else L.len F :=
    fun F => rfl
  have hflipg : ∀ g : G, L'.flip (F₀.image (g • ·)) (L.len F₀) = fun i => g • q i := fun g => by
    have hl := (hE.twoCell g F₀ hF₀).2.2.1
    have ee : (∃ g' : G, F₀.image (g' • ·) = F₀.image (g • ·)) ∧
        L.len F₀ = L.len (F₀.image (g • ·)) := ⟨⟨g, rfl⟩, hl.symm⟩
    refine (dif_pos ee).trans ?_
    rw [eq_of_image_eq ρ hF₀ ee.1.choose_spec]
  have hlt : ∀ {F j}, j < L.len F → L'.flip F j = L.flip F j := fun {F j} hj =>
    dif_neg fun h => by omega
  have hlenge : ∀ F, L.len F ≤ L'.len F := fun F => by rw [hlen]; split <;> omega
  have hq' : ∀ g : G, quadSet (L'.flip (F₀.image (g • ·)) (L.len F₀)) =
      (quadSet q).image (g • ·) := fun g => by
    rw [hflipg]; simp [quadSet, Finset.image_image, Function.comp_def]
  have hpos : ∀ g : G, L.len F₀ < L'.len (F₀.image (g • ·)) := fun g => by
    rw [hlen, if_pos ⟨g, rfl⟩, (hE.twoCell g F₀ hF₀).2.2.1]; omega
  -- a translate of the flat member on a triangle of a two-dimensional cell
  have hflat : ∀ {F t} (g : G), IsTwoCell S F → F ⊆ A.image (g • ·) → t ⊆ F → t.card = 3 →
      t ⊆ (quadSet q).image (g • ·) → LinearIndepOn ℝ S.site (t : Set ι) →
      F = F₀.image (g • ·) ∧
        t ∈ oldPair (L'.flip F (L.len F₀)) ∪ newPair (L'.flip F (L.len F₀)) := by
    intro F t g hF hFB htF h3 htq hi
    have hgF := isTwoCell_image ρ hF₀ g
    have he : F = F₀.image (g • ·) := hL.twoCell_unique hF hgF (isCellSet_image ρ hA g).1 hFB
      (Finset.image_subset_image (hAF ▸ (hL.twoCell_spec hF₀).2.1)) htF
      (htq.trans (hq' g ▸ (hL'.isFlipSequence hgF).quadSet_subset (hpos g))) hi h3
    subst he
    exact ⟨rfl, mem_pair_of_subset_quadSet (hL'.isFlip _ hgF _ (hpos g)).injective
      ((hq' g).symm ▸ htq) h3⟩
  -- carriers
  have carrier : ∀ {F k t u}, IsTwoCell S F → k ≤ L.len F → t ∈ L.stage F k →
      L₁.IsCarrier F k t u → L'.IsCarrier F k t (topNode G L A (quadSet q) F₀ u) := by
    intro F k t u hF hk ht hu
    obtain ⟨htF, hi, h3⟩ := hL.stage_spec hF hk ht
    rw [Layout.IsCarrier.eq_def] at hu ⊢
    rw [owner_congr (q' := L'.flip F) (q := L.flip F) (fun j hj => hlt (by omega))]
    change (match owner (L.flip F) k t with | none => _ | some j => _) at hu
    cases ho : owner (L.flip F) k t with
    | some j =>
      rw [ho] at hu
      subst hu
      exact replaceNode_of_ne fun g => by simp [moveNode]
    | none =>
      rw [ho] at hu
      obtain ⟨s, hs, hts, rfl⟩ := hu
      have hq : ∀ g : G, moveNode g (.inl (A, quadSet q) : Node ι) ≠ .inl (L.below F, s) := by
        intro g he
        simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := hflat g hF (he.1 ▸ (hL.twoCell_spec hF).1) htF h3 (he.2 ▸ hts) hi
        exact (hL.cells _ hF).2.2.1 (he.1.symm.trans
          (((hE.twoCell g F₀ hF₀).2.1.trans (by rw [hAF])).symm))
      exact ⟨s, ((htri₁ _ (hL.cells F hF).1 s).1 hs).resolve_right
        (fun ⟨g, h1, h2⟩ => hq g (by simp [moveNode, h1, h2])), hts, replaceNode_of_ne hq⟩
  have hne : ∀ {B r}, (¬∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = r) →
      ∀ g : G, moveNode g (.inl (A, quadSet q) : Node ι) ≠ .inl (B, r) := fun e g he => by
    simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
    exact e ⟨g, he⟩
  -- the flat member and a simplex above it
  have main : ∀ {B s' t} (g : G), A.image (g • ·) = B → t.card = 3 →
      t ⊆ (quadSet q).image (g • ·) → s' ∈ tri' B → t ⊆ s' →
      L'.Mate S (topNode G L A (quadSet q) F₀ (moveNode g (.inl (A, quadSet q))))
        (.inl (B, s')) t := by
    intro B s' t g hB h3 htq hs' hts'
    subst hB
    have hgF := isTwoCell_image ρ hF₀ g
    have hab : L'.above (F₀.image (g • ·)) = A.image (g • ·) :=
      (hE.twoCell g F₀ hF₀).2.1.trans (by rw [hAF])
    have htF : t ⊆ F₀.image (g • ·) :=
      htq.trans (hq' g ▸ (hL'.isFlipSequence hgF).quadSet_subset (hpos g))
    have hl : L'.len (F₀.image (g • ·)) = L.len F₀ + 1 := by
      rw [hlen, if_pos ⟨g, rfl⟩, (hE.twoCell g F₀ hF₀).2.2.1]
    have hn : t ∈ L'.stage (F₀.image (g • ·)) (L.len F₀ + 1) := by
      rw [← hl, hL'.stage_len _ hgF, hL'.mem_faceTrace hgF (hL'.cells _ hgF).2.1, hab]
      exact ⟨htF, h3, s', hs', hts'⟩
    have hnew : t ∈ newPair (L'.flip (F₀.image (g • ·)) (L.len F₀)) := by
      rcases Finset.mem_union.1 (mem_pair_of_subset_quadSet
        (hL'.isFlip _ hgF _ (hpos g)).injective ((hq' g).symm ▸ htq) h3) with h | h
      · rw [(hL'.isFlip _ hgF _ (hpos g)).eq_union, Finset.mem_union, Finset.mem_sdiff] at hn
        exact hn.elim (fun h' => absurd h h'.2) id
      · exact h
    rw [topNode, replaceNode_move hfree]
    have := Layout.Glued.cap (L := L') (S := S) (s := s') (t := t) hgF (by rwa [hl])
      (show L'.IsCarrier (F₀.image (g • ·)) (L'.len (F₀.image (g • ·))) t
          (.inr (F₀.image (g • ·), L.len F₀)) by
        rw [hl, Layout.IsCarrier.eq_def, show owner (L'.flip (F₀.image (g • ·))) (L.len F₀ + 1) t =
          some (L.len F₀) from if_pos hnew])
      (by rw [hab]; exact hs') hts'
    rw [hab] at this
    exact .inl this
  refine hM.map hmove ?_ (fun g u hu => replaceNode_equivariant hfree g rfl) ?_ ?_ ?_
  · intro u hu
    by_cases e : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = u
    · obtain ⟨g, rfl⟩ := e
      rw [topNode, replaceNode_move hfree]
      exact ⟨⟨isTwoCell_image ρ hF₀ g, hpos g⟩, hq' g⟩
    · rw [topNode, replaceNode_of_ne (not_exists.1 e)]
      rcases u with ⟨B, s⟩ | ⟨F, j⟩
      · exact ⟨⟨hu.1, ((htri₁ B hu.1 s).1 hu.2).resolve_right fun ⟨g, h1, h2⟩ =>
          e ⟨g, by simp [moveNode, h1, h2]⟩⟩, rfl⟩
      · obtain ⟨hF, hj⟩ := hu
        change j < L.len F at hj
        exact ⟨⟨hF, lt_of_lt_of_le hj (hlenge F)⟩, congrArg quadSet (hlt hj)⟩
  · intro u v hu hv he
    have hclash : ∀ (g : G) u, L₁.IsTet S u → (¬∃ g' : G,
        moveNode g' (.inl (A, quadSet q) : Node ι) = u) →
        (moveNode g (.inr (F₀, L.len F₀)) : Node ι) ≠ u := by
      rintro g u hu - rfl
      have := hu.2
      change L.len F₀ < L.len (F₀.image (g • ·)) at this
      rw [(hE.twoCell g F₀ hF₀).2.2.1] at this
      omega
    by_cases eu : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = u <;>
      by_cases ev : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = v
    all_goals simp only [topNode] at he
    · obtain ⟨g, rfl⟩ := eu
      obtain ⟨g', rfl⟩ := ev
      rw [replaceNode_move hfree, replaceNode_move hfree] at he
      simp only [moveNode, Sum.map_inr, Prod.map_apply, Sum.inr.injEq, Prod.mk.injEq] at he
      rw [eq_of_image_eq ρ hF₀ he.1]
    · obtain ⟨g, rfl⟩ := eu
      rw [replaceNode_move hfree, replaceNode_of_ne (not_exists.1 ev)] at he
      exact absurd he (hclash g v hv ev)
    · obtain ⟨g, rfl⟩ := ev
      rw [replaceNode_move hfree, replaceNode_of_ne (not_exists.1 eu)] at he
      exact absurd he.symm (hclash g u hu eu)
    · rwa [replaceNode_of_ne (not_exists.1 eu), replaceNode_of_ne (not_exists.1 ev)] at he
  · intro w hw
    rcases w with ⟨B, s⟩ | ⟨F, j⟩
    · refine ⟨.inl (B, s), ⟨hw.1, (htri₁ B hw.1 s).2 (.inl hw.2)⟩, ?_⟩
      refine replaceNode_of_ne fun g he => ?_
      simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine not_linearIndepOn_quadSet
        (hL'.isFlip _ (isTwoCell_image ρ hF₀ g) _ (hpos g)) ?_
      have := (hL'.tri_isTriangulation _ hw.1).indep _ hw.2
      rwa [hq']
    · obtain ⟨hF, hj⟩ := hw
      by_cases e : j < L.len F
      · exact ⟨.inr (F, j), ⟨hF, e⟩, replaceNode_of_ne fun g => by simp [moveNode]⟩
      · rw [hlen] at hj
        split at hj
        next eF =>
          obtain rfl : j = L.len F := by omega
          obtain ⟨g, rfl⟩ := eF
          refine ⟨moveNode g (.inl (A, quadSet q)), hmove g _ ⟨hA, (htri₁ A hA _).2
            (.inr ⟨1, by simp, by simp⟩)⟩, ?_⟩
          rw [topNode, replaceNode_move hfree, (hE.twoCell g F₀ hF₀).2.2.1]
          rfl
        next => omega
  · intro u v t _ _ hR
    suffices key : ∀ {u v}, L₁.Glued S u v t → L'.Mate S (topNode G L A (quadSet q) F₀ u)
        (topNode G L A (quadSet q) F₀ v) t from
      hR.elim key fun h => (key h).symm
    intro u v hg
    cases hg with
    | @inner B s s' _ hB hs hs' hss hi h3 =>
      have hts : t ⊆ s := hi ▸ Finset.inter_subset_left
      have hts' : t ⊆ s' := hi ▸ Finset.inter_subset_right
      have one : ∀ {s s'}, t ⊆ s → t ⊆ s' → s ≠ s' → s' ∈ tri₁ B → ∀ g : G,
          A.image (g • ·) = B → (quadSet q).image (g • ·) = s →
          L'.Mate S (topNode G L A (quadSet q) F₀ (.inl (B, s)))
            (topNode G L A (quadSet q) F₀ (.inl (B, s'))) t := by
        intro s s' hts hts' hss hs' g h1 h2
        have e : ¬∃ g' : G, A.image (g' • ·) = B ∧ (quadSet q).image (g' • ·) = s' :=
          fun ⟨g', h1', h2'⟩ => hss (by
            rw [← h2, ← h2', eq_of_cell_image_eq ρ hA (h1.trans h1'.symm)])
        rw [show topNode G L A (quadSet q) F₀ (.inl (B, s')) = .inl (B, s') from
            replaceNode_of_ne (hne e),
          show (Sum.inl (B, s) : Node ι) = moveNode g (.inl (A, quadSet q)) by
            simp [moveNode, h1, h2]]
        exact main g h1 h3 (h2 ▸ hts) (((htri₁ B hB s').1 hs').resolve_right e) hts'
      by_cases eq₁ : ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s
      · obtain ⟨g, h1, h2⟩ := eq₁
        exact one hts hts' hss hs' g h1 h2
      by_cases eq₂ : ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s'
      · obtain ⟨g, h1, h2⟩ := eq₂
        exact (one hts' hts hss.symm hs g h1 h2).symm
      rw [topNode, replaceNode_of_ne (hne eq₁), replaceNode_of_ne (hne eq₂)]
      exact .inl (.inner hB (((htri₁ B hB s).1 hs).resolve_right eq₁)
        (((htri₁ B hB s').1 hs').resolve_right eq₂) hss hi h3)
    | @lay F _ k _ hF hk ht hu =>
      change k < L.len F at hk
      rw [show topNode G L A (quadSet q) F₀ (.inr (F, k)) = .inr (F, k) from
        replaceNode_of_ne fun g => by simp [moveNode]]
      exact .inl (.lay hF (lt_of_lt_of_le hk (hlenge F)) (by rw [hlt hk]; exact ht)
        (carrier hF hk.le ((hL.isFlip F hF k hk).old_subset ht) hu))
    | @cap F _ s _ hF ht hu hs hts =>
      change t ∈ L.stage F (L.len F) at ht
      change s ∈ tri₁ (L.above F) at hs
      obtain ⟨htF, hi, h3⟩ := hL.stage_spec hF le_rfl ht
      have hcar := carrier hF le_rfl ht hu
      by_cases hq : ∃ g : G, moveNode g (.inl (A, quadSet q) : Node ι) = .inl (L.above F, s)
      · -- the flip is laid on the triangle
        obtain ⟨g, hg⟩ := hq
        have he := hg
        simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, hmem⟩ := hflat g hF (he.1 ▸ (hL.twoCell_spec hF).2.1) htF h3 (he.2 ▸ hts) hi
        have hstage : L'.stage (F₀.image (g • ·)) (L.len F₀) = L.stage (F₀.image (g • ·))
            (L.len F₀) := if_neg fun h => by
          rw [(hE.twoCell g F₀ hF₀).2.2.1] at h
          omega
        rw [(hE.twoCell g F₀ hF₀).2.2.1] at ht hcar
        have hold : t ∈ oldPair (L'.flip (F₀.image (g • ·)) (L.len F₀)) :=
          (Finset.mem_union.1 hmem).resolve_right fun h =>
            ((hL'.isFlipSequence hF).mem_newPair (hpos g) h).2 (hstage ▸ ht)
        rw [show topNode G L A (quadSet q) F₀ (.inl ((L₁).above (F₀.image (g • ·)), s)) =
          .inr (F₀.image (g • ·), L.len F₀) by
            show topNode G L A (quadSet q) F₀ (.inl (L.above (F₀.image (g • ·)), s)) = _
            rw [← hg, topNode, replaceNode_move hfree]
            rfl]
        exact .inl (.lay hF (hpos g) hold hcar)
      · rw [show topNode G L A (quadSet q) F₀ (.inl ((L₁).above F, s)) = .inl (L.above F, s) from
          replaceNode_of_ne (not_exists.1 hq)]
        have hs' : s ∈ tri' (L.above F) := ((htri₁ _ (hL.cells F hF).2.1 s).1 hs).resolve_right
          fun ⟨g, h1, h2⟩ => hq ⟨g, by simp [moveNode, h1, h2]⟩
        have htt : t ∈ L'.stage F (L'.len F) := by
          rw [hL'.stage_len F hF, hL'.mem_faceTrace hF (hL'.cells F hF).2.1]
          exact ⟨htF, h3, s, hs', hts⟩
        refine .inl (.cap hF htt ?_ hs' hts)
        by_cases eF : ∃ g : G, F₀.image (g • ·) = F
        · have hl : L'.len F = L.len F + 1 := by rw [hlen, if_pos eF]
          have hlast : L.len F < L'.len F := by omega
          have hnot : t ∉ newPair (L'.flip F (L.len F)) := fun h => by
            refine ((hL'.isFlipSequence hF).mem_newPair hlast h).2 ?_
            show t ∈ ite _ _ _
            rw [if_neg fun h' => by omega]
            exact ht
          rw [hl, Layout.IsCarrier.eq_def, show owner (L'.flip F) (L.len F + 1) t =
            owner (L'.flip F) (L.len F) t from if_neg hnot]
          exact (Layout.IsCarrier.eq_def _ _ _ _ _).mp hcar
        · rw [hlen, if_neg eF]
          exact hcar

end SpineCalculus.CellFlips

end
