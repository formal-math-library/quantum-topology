/-
A 2–3 move read off the lifted tetrahedra of two developments.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Orientation
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Criteria
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Renumbered

/-!
# Lifted 2–3 moves

Two developments differ by a 2–3 move at five points when the translates of two lifted tetrahedra
of the first correspond to those of three of the second, the others correspond one to one with
their vertices and orientations, and corresponding sides are glued to corresponding tetrahedra.
Then the developments are linked.

## Main definitions

* `SpineCalculus.Development.Related`: kept tetrahedra and translates of the exchanged ones.
* `SpineCalculus.Development.IsLiftedTwoThree`

## Main results

* `SpineCalculus.Development.IsLiftedTwoThree.isIndexLinked`
-/

noncomputable section

open Finset Function Equiv TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus.PolygonFlips SpineCalculus.MoveTransport
open scoped Manifold

namespace SpineCalculus.Development

variable {M : Type*} [TopologicalSpace M] {T T' : GluedTetrahedra M} {G P : Type*} [Group G]

/-- The tetrahedra are kept ones that correspond, or lie in one translate of the exchanged ones. -/
def Related (old : Fin 2 → G × T.Tet) (new : Fin 3 → G × T'.Tet)
    (keep : G × T.Tet → G × T'.Tet → Prop) (L : G × T.Tet) (L' : G × T'.Tet) : Prop :=
  keep L L' ∨ ∃ (γ : G) (j : Fin 2) (k : Fin 3),
    L = (γ * (old j).1, (old j).2) ∧ L' = (γ * (new k).1, (new k).2)

/-- The tetrahedra of the five points: a triangle of an old one is in one new one at most. -/
theorem card_image_inter_le : ∀ (j : Fin 2) (k l : Fin 3), k ≠ l →
    #(univ.image (missedOld j).succAbove ∩ (univ.image (missedNew k).succAbove ∩
      univ.image (missedNew l).succAbove)) ≤ 2 := by
  decide +kernel

variable [MulAction G P] [DecidableEq P]

/-- The developments differ by a lifted 2–3 move at the points `p`. -/
structure IsLiftedTwoThree (D : Development T G P) (D' : Development T' G P) (p : Fin 5 → P)
    (old : Fin 2 → G × T.Tet) (new : Fin 3 → G × T'.Tet)
    (keep : G × T.Tet → G × T'.Tet → Prop) : Prop where
  injective_p : Injective p
  injective : ∀ t, Injective (D.vertex t)
  injective' : ∀ t, Injective (D'.vertex t)
  old_injective : Injective fun j => (old j).2
  new_injective : Injective fun k => (new k).2
  order_old : ∀ j, ∃ O : Perm (Fin 4), Perm.sign O = 1 ∧
    ∀ a, D.liftVert (old j) a = p ((missedOld j).succAbove (O a))
  order_new : ∀ k, ∃ O : Perm (Fin 4), Perm.sign O = (if k = 1 then -1 else 1) ∧
    ∀ a, D'.liftVert (new k) a = p ((missedNew k).succAbove (O a))
  glued_old : ∀ b, D.liftVert (old 0) b = p 0 → (D.liftNb (old 0, b)).1 = old 1
  glued_new : ∀ k l, k ≠ l → ∀ b, D'.liftVert (new k) b = p (missedNew l) →
    (D'.liftNb (new k, b)).1 = new l
  notMem : ∀ L L', keep L L' → (∀ j, (old j).2 ≠ L.2) ∧ ∀ k, (new k).2 ≠ L'.2
  exists_keep : ∀ L : G × T.Tet, (∀ j, (old j).2 ≠ L.2) → ∃ L', keep L L'
  exists_keep' : ∀ L' : G × T'.Tet, (∀ k, (new k).2 ≠ L'.2) → ∃ L, keep L L'
  keep_right_unique : ∀ L L₁ L₂, keep L L₁ → keep L L₂ → L₁ = L₂
  keep_left_unique : ∀ L₁ L₂ L', keep L₁ L' → keep L₂ L' → L₁ = L₂
  keep_mul : ∀ (γ : G) L L', keep L L' → keep (γ * L.1, L.2) (γ * L'.1, L'.2)
  tetVerts_keep : ∀ L L', keep L L' → tetVerts D'.liftVert L' = tetVerts D.liftVert L
  even : ∀ L L', keep L L' → ∀ σ : Perm (Fin 4),
    (∀ a, D'.liftVert L' (σ a) = D.liftVert L a) → Perm.sign σ = 1
  related_nb : ∀ (s : (G × T.Tet) × Fin 4) (s' : (G × T'.Tet) × Fin 4),
    Related old new keep s.1 s'.1 → sideVerts D.liftVert s = sideVerts D'.liftVert s' →
      Related old new keep (D.liftNb s).1 (D'.liftNb s').1

variable {D : Development T G P} {D' : Development T' G P}

/-- Translates of sides have the translated triangles. -/
theorem sideVerts_mul (γ : G) (L : G × T.Tet) (b : Fin 4) :
    sideVerts D.liftVert ((γ * L.1, L.2), b) = (sideVerts D.liftVert (L, b)).image (γ • ·) := by
  simp only [sideVerts, image_image]
  exact image_congr fun a _ => D.liftVert_mul γ L a

/-- Sides with the vertices in correspondence have one triangle. -/
theorem sideVerts_eq_of_perm {L : G × T.Tet} {L' : G × T'.Tet} {b b' : Fin 4} (ρ : Perm (Fin 4))
    (hb : ρ b = b') (h : ∀ a, a ≠ b → D'.liftVert L' (ρ a) = D.liftVert L a) :
    sideVerts D.liftVert (L, b) = sideVerts D'.liftVert (L', b') := by
  simp only [sideVerts, ← hb]
  conv_rhs => rw [← image_univ_equiv ρ, ← image_erase ρ.injective, image_image]
  exact image_congr fun a ha => (h a (ne_of_mem_erase ha)).symm

namespace IsLiftedTwoThree

variable {p : Fin 5 → P} {old : Fin 2 → G × T.Tet} {new : Fin 3 → G × T'.Tet}
  {keep : G × T.Tet → G × T'.Tet → Prop} (h : IsLiftedTwoThree D D' p old new keep)

include h

/-- Translates of related tetrahedra are related. -/
theorem related_mul (γ : G) {L : G × T.Tet} {L' : G × T'.Tet} (hr : Related old new keep L L') :
    Related old new keep (γ * L.1, L.2) (γ * L'.1, L'.2) := by
  obtain hk | ⟨δ, j, k, rfl, rfl⟩ := hr
  · exact .inl (h.keep_mul γ _ _ hk)
  · exact .inr ⟨γ * δ, j, k, by simp only [mul_assoc], by simp only [mul_assoc]⟩

/-- A triangle fixes the tetrahedron related to another. -/
theorem related_unique {L : G × T.Tet} {L₁ L₂ : G × T'.Tet} (h₁ : Related old new keep L L₁)
    (h₂ : Related old new keep L L₂) {b b₁ b₂ : Fin 4}
    (e₁ : sideVerts D.liftVert (L, b) = sideVerts D'.liftVert (L₁, b₁))
    (e₂ : sideVerts D.liftVert (L, b) = sideVerts D'.liftVert (L₂, b₂)) : L₁ = L₂ := by
  obtain hk₁ | ⟨γ, j, k, rfl, rfl⟩ := h₁ <;> obtain hk₂ | ⟨δ, i, l, hδ, rfl⟩ := h₂
  · exact h.keep_right_unique _ _ _ hk₁ hk₂
  · exact absurd (congrArg Prod.snd hδ).symm ((h.notMem _ _ hk₁).1 i)
  · exact absurd rfl ((h.notMem _ _ hk₂).1 j)
  · simp only [Prod.mk.injEq] at hδ
    obtain ⟨hγ, hj⟩ := hδ
    obtain rfl : j = i := h.old_injective hj
    obtain rfl : γ = δ := mul_right_cancel hγ
    by_cases hkl : k = l
    · rw [hkl]
    exfalso
    rw [sideVerts_mul, sideVerts_mul] at e₁ e₂
    have e₁' := image_injective (MulAction.injective γ) e₁
    have e₂' := image_injective (MulAction.injective γ) e₂
    obtain ⟨O, -, hO⟩ := h.order_old j
    obtain ⟨O₁, -, hO₁⟩ := h.order_new k
    obtain ⟨O₂, -, hO₂⟩ := h.order_new l
    have h0 : sideVerts D.liftVert (old j, b) ⊆ (univ.image (missedOld j).succAbove).image p := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_image.2 ⟨_, mem_image_of_mem _ (mem_univ (O a)), (hO a).symm⟩
    have h1 : sideVerts D.liftVert (old j, b) ⊆ (univ.image (missedNew k).succAbove).image p := by
      rw [e₁']
      intro x hx
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_image.2 ⟨_, mem_image_of_mem _ (mem_univ (O₁ a)), (hO₁ a).symm⟩
    have h2 : sideVerts D.liftVert (old j, b) ⊆ (univ.image (missedNew l).succAbove).image p := by
      rw [e₂']
      intro x hx
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_image.2 ⟨_, mem_image_of_mem _ (mem_univ (O₂ a)), (hO₂ a).symm⟩
    have hle := card_le_card (subset_inter h0 (subset_inter h1 h2))
    rw [card_sideVerts (s := (old j, b)) (D.injective_liftVert h.injective _),
      ← image_inter _ _ h.injective_p, ← image_inter _ _ h.injective_p,
      card_image_of_injective _ h.injective_p] at hle
    have := card_image_inter_le j k l hkl
    omega

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {A : Type*}
  [AddCommGroup A] [IsAddTorsionFree A] {ξ : Shift G P A}
  (hM : Nonempty (Manifold3.BoundaryTori M r))
  (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
  (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
  (hE' : T'.IsOneEfficient) (hD : D.IsFaithful ξ) (hD' : D'.IsFaithful ξ)

include hM hfree hT hT' hE hE' hD hD'

/-- **A lifted 2–3 move links.** -/
theorem isIndexLinked : IsIndexLinked ξ D D' := by
  classical
  choose O hOs hO using h.order_old
  choose O' hO's hO' using h.order_new
  -- the base lifts of the first development
  set c : T.Tet → G := extend (fun j => (old j).2) (fun j => (old j).1) (fun _ => 1) with hc
  have c_old : ∀ j, c (old j).2 = (old j).1 := fun j => h.old_injective.extend_apply _ _ j
  have c_out : ∀ t, (∀ j, (old j).2 ≠ t) → c t = 1 := fun t ht =>
    extend_apply' _ _ _ fun ⟨j, hj⟩ => ht j hj
  -- the tetrahedra kept
  have hkeep : ∀ t : {t // t ∉ Set.range fun j => (old j).2},
      ∃ L' : G × T'.Tet, keep (1, t.1) L' := fun t => h.exists_keep _ fun j hj => t.2 ⟨j, hj⟩
  choose K hK using hkeep
  have hKnew : ∀ t, (K t).2 ∉ Set.range fun k => (new k).2 := fun t ⟨k, hk⟩ =>
    (h.notMem _ _ (hK t)).2 k hk
  let e : {t // t ∉ Set.range fun j => (old j).2} ≃ {t // t ∉ Set.range fun k => (new k).2} :=
    Equiv.ofBijective (fun t => ⟨(K t).2, hKnew t⟩) (by
      refine ⟨fun t u htu => ?_, fun w => ?_⟩
      · have htu' : (K t).2 = (K u).2 := congrArg Subtype.val htu
        have hu := h.keep_mul ((K t).1 * (K u).1⁻¹) _ _ (hK u)
        rw [inv_mul_cancel_right, mul_one, ← htu'] at hu
        exact Subtype.ext (congrArg Prod.snd (h.keep_left_unique _ _ _ (hK t) hu))
      · obtain ⟨L, hL⟩ := h.exists_keep' (1, w.1) fun k hk => w.2 ⟨k, hk⟩
        have ht : L.2 ∉ Set.range fun j => (old j).2 := fun ⟨j, hj⟩ => (h.notMem _ _ hL).1 j hj
        have hL1 := h.keep_mul L.1⁻¹ _ _ hL
        simp only [inv_mul_cancel] at hL1
        exact ⟨⟨L.2, ht⟩, Subtype.ext
          (congrArg Prod.snd (h.keep_right_unique _ _ _ (hK ⟨L.2, ht⟩) hL1))⟩)
  -- the base lifts and the numberings of the second
  have hdata : ∀ t' : T'.Tet, ∃ (γ : G) (σ : Perm (Fin 4)), Perm.sign σ = 1 ∧
      (∀ k, (new k).2 = t' → γ = (new k).1 ∧ σ = 1) ∧
      ∀ t, (e t).1 = t' → keep (1, t.1) (γ, t') ∧
        ∀ a, D'.liftVert (γ, t') (σ.symm a) = D.vertex t.1 a := by
    intro t'
    by_cases hn : ∃ k, (new k).2 = t'
    · obtain ⟨k, rfl⟩ := hn
      refine ⟨(new k).1, 1, map_one _, fun l hl => ?_, fun t ht => absurd ⟨k, ht.symm⟩ (e t).2⟩
      rw [h.new_injective hl]
      exact ⟨rfl, rfl⟩
    · obtain ⟨t, ht⟩ := e.surjective ⟨t', fun ⟨k, hk⟩ => hn ⟨k, hk⟩⟩
      obtain rfl : (K t).2 = t' := congrArg Subtype.val ht
      have hmem : ∀ a, ∃ b, D'.liftVert (K t) b = D.vertex t.1 a := fun a => by
        have : D.vertex t.1 a ∈ tetVerts D'.liftVert (K t) := by
          rw [h.tetVerts_keep _ _ (hK t)]
          exact mem_image.2 ⟨a, mem_univ _, one_smul G _⟩
        obtain ⟨b, -, hb⟩ := mem_image.1 this
        exact ⟨b, hb⟩
      choose ρ hρ using hmem
      let ρ' : Perm (Fin 4) := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1
        fun a b hab => h.injective t.1 (by rw [← hρ, hab, hρ]))
      have hρ' : ∀ a, D'.liftVert (K t) (ρ' a) = D.liftVert (1, t.1) a := fun a =>
        (hρ a).trans (one_smul G _).symm
      refine ⟨(K t).1, ρ'⁻¹, by rw [Perm.sign_inv, h.even _ _ (hK t) ρ' hρ'],
        fun k hk => absurd ⟨k, hk⟩ hn, fun u hu => ?_⟩
      obtain rfl : u = t := e.injective (Subtype.ext hu)
      exact ⟨hK u, hρ⟩
  choose c' σ hσs hσnew hσkeep using hdata
  let D₁ : Development T G P := D.gauge c
  let T₂ : GluedTetrahedra M := T'.relabel 1 σ
  let D₂ : Development T₂ G P := D'.renumber σ c'
  let o : Fin 2 → T.Tet := fun j => (old j).2
  let n : Fin 3 → T'.Tet := fun k => (new k).2
  have hinj₁ : ∀ t, Injective (D₁.vertex t) := fun t a b hab =>
    h.injective t (smul_left_cancel _ hab)
  have hinj₂ : ∀ t, Injective (D₂.vertex t) := fun t a b hab =>
    (σ t).symm.injective (h.injective' t (smul_left_cancel (c' t) hab))
  have hold : ∀ j a, D₁.vertex (o j) a = p ((missedOld j).succAbove (O j a)) := fun j a => by
    rw [← hO]
    show c (o j) • D.vertex (o j) a = _
    rw [c_old]
    rfl
  have hnew : ∀ k a, D₂.vertex (n k) a = p ((missedNew k).succAbove (O' k a)) := fun k a => by
    rw [← hO']
    show c' (n k) • D'.vertex (n k) ((σ (n k)).symm a) = _
    rw [(hσnew _ k rfl).1, (hσnew _ k rfl).2]
    rfl
  have hkept : ∀ t, D₂.vertex (e t).1 = D₁.vertex t.1 := fun t => funext fun a => by
    show c' _ • D'.vertex _ _ = c t.1 • D.vertex t.1 a
    rw [c_out t.1 fun j hj => t.2 ⟨j, hj⟩, one_smul]
    exact (hσkeep _ t rfl).2 a
  -- sides of the moved developments as lifted sides
  let ι : T.Tet × Fin 4 → (G × T.Tet) × Fin 4 := fun x => ((c x.1, x.1), x.2)
  let ι' : T₂.Tet × Fin 4 → (G × T'.Tet) × Fin 4 :=
    fun w => ((c' w.1, w.1), (σ w.1).symm w.2)
  have hnb : ∀ x : T.Tet × Fin 4, D.liftNb (ι x) =
      ((D₁.deck x.1 x.2 * c (T.neighbourSide x.1 x.2).1, (T.neighbourSide x.1 x.2).1),
        (T.neighbourSide x.1 x.2).2) := fun x => by
    simp [ι, liftNb, D₁, gauge]
  have hnb' : ∀ w : T₂.Tet × Fin 4, D'.liftNb (ι' w) =
      ((D₂.deck w.1 w.2 * c' (T₂.neighbourSide w.1 w.2).1, (T₂.neighbourSide w.1 w.2).1),
        (σ (T₂.neighbourSide w.1 w.2).1).symm (T₂.neighbourSide w.1 w.2).2) := by
    rintro ⟨t', b⟩
    obtain ⟨b, rfl⟩ := (σ t').surjective b
    obtain ⟨-, hns, hdk⟩ := D'.renumber_spec σ c' t' b
    simp [ι', liftNb, D₂, T₂, hns, hdk]
  have hcorr : ∀ {x x' φ}, SidesCorrespond o n e O O' x x' φ →
      Related old new keep (ι x).1 (ι' x').1 ∧
        sideVerts D.liftVert (ι x) = sideVerts D'.liftVert (ι' x') := by
    intro x x' φ hx
    obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ x.2 := exists_ne _
    refine ⟨?_, sideVerts_eq_of_perm (φ.trans (σ x'.1).symm) ?_ fun v hv => ?_⟩
    · obtain ⟨hx1, rfl, -⟩ | ⟨j, k, hx1, -, hx', -⟩ := hx
      · refine .inl ?_
        show keep (c x.1, x.1) (c' _, _)
        rw [c_out x.1 fun j hj => hx1 ⟨j, hj⟩]
        exact (hσkeep _ ⟨x.1, hx1⟩ rfl).1
      · refine .inr ⟨1, j, k, ?_, ?_⟩
        · simp [ι, hx1, o, c_old]
        · simp [ι', hx', n, (hσnew _ k rfl).1]
    · show (σ x'.1).symm (φ x.2) = _
      rw [(vertex_sidesCorrespond D₁ D₂ hold hnew hkept hx ha).1]
    · exact (vertex_sidesCorrespond D₁ D₂ hold hnew hkept hx hv).2
  have houter : ∀ x x' φ, SidesCorrespond o n e O O' x x' φ → ∀ y' ψ,
      SidesCorrespond o n e O O' (T.neighbourSide x.1 x.2) y' ψ →
        T₂.neighbourSide x'.1 x'.2 = y' ∧ D₂.deck x'.1 x'.2 = D₁.deck x.1 x.2 := by
    intro x x' φ hx y' ψ hy
    obtain ⟨hr, he⟩ := hcorr hx
    obtain ⟨hry, hey⟩ := hcorr hy
    have hP := D.isPairing_lift h.injective
    have hP' := D'.isPairing_lift h.injective'
    set δ := D₁.deck x.1 x.2
    have r1 := h.related_nb _ _ hr he
    have r2 := h.related_mul δ hry
    have s1 : sideVerts D.liftVert (D.liftNb (ι x)) = sideVerts D'.liftVert (D'.liftNb (ι' x')) :=
      by rw [hP.verts_nb, hP'.verts_nb, he]
    have s2 : sideVerts D.liftVert (D.liftNb (ι x)) =
        sideVerts D'.liftVert (((δ * (ι' y').1.1, (ι' y').1.2)), (ι' y').2) := by
      rw [hnb, show ((δ * c (T.neighbourSide x.1 x.2).1, (T.neighbourSide x.1 x.2).1),
        (T.neighbourSide x.1 x.2).2) = (((δ * (ι (T.neighbourSide x.1 x.2)).1.1,
          (ι (T.neighbourSide x.1 x.2)).1.2)), (ι (T.neighbourSide x.1 x.2)).2) from rfl,
        sideVerts_mul, sideVerts_mul]
      exact congrArg _ hey
    have e1 : (D.liftNb (ι x)).1 =
        (δ * (ι (T.neighbourSide x.1 x.2)).1.1, (ι (T.neighbourSide x.1 x.2)).1.2) :=
      congrArg Prod.fst (hnb x)
    have hu := h.related_unique r1 (e1 ▸ r2) (b := (D.liftNb (ι x)).2) s1 s2
    have hs : D'.liftNb (ι' x') = ((δ * (ι' y').1.1, (ι' y').1.2), (ι' y').2) :=
      Prod.ext hu (sideVerts_injective (hP'.injective (D'.liftNb (ι' x')).1)
        (s1.symm.trans (s2.trans (by rw [hu]))))
    rw [hnb' x'] at hs
    simp only [ι', Prod.mk.injEq] at hs
    obtain ⟨⟨hdeck, ht⟩, hb⟩ := hs
    refine ⟨Prod.ext ht ?_, ?_⟩
    · rw [ht] at hb
      exact (σ y'.1).symm.injective hb
    · rw [ht] at hdeck
      exact mul_right_cancel hdeck
  have hinner : ∀ a, (missedOld 0).succAbove (O 0 a) = 0 →
      (T.neighbourSide (o 0) a).1 = o 1 ∧ D₁.deck (o 0) a = 1 := fun a ha => by
    have h1 := h.glued_old a (by rw [hO, ha])
    have h2 := hnb (o 0, a)
    rw [show ι (o 0, a) = (old 0, a) from Prod.ext (Prod.ext (c_old 0) rfl) rfl] at h2
    rw [h2, Prod.ext_iff] at h1
    obtain ⟨h11, h12⟩ := h1
    simp only at h11 h12
    rw [h12, c_old] at h11
    exact ⟨h12, mul_eq_right.1 h11⟩
  have hinner' : ∀ k l, k ≠ l → ∀ a, (missedNew k).succAbove (O' k a) = missedNew l →
      (T₂.neighbourSide (n k) a).1 = n l ∧ D₂.deck (n k) a = 1 := fun k l hkl a ha => by
    have h1 := h.glued_new k l hkl a (by rw [hO', ha])
    have h2 := hnb' (n k, a)
    rw [show ι' (n k, a) = (new k, a) from Prod.ext (Prod.ext (hσnew _ k rfl).1 rfl)
      (by show (σ (n k)).symm a = a; rw [(hσnew _ k rfl).2]; rfl)] at h2
    rw [h2, Prod.ext_iff] at h1
    obtain ⟨h11, h12⟩ := h1
    simp only at h11 h12
    rw [h12, (hσnew _ l rfl).1] at h11
    exact ⟨h12, mul_eq_right.1 h11⟩
  have hT₂' := hT'.relabel (e := 1) hσs
  have hE₂ := hT'.isOneEfficient_relabel (e := 1) hE' hσs
  have l1 : IsIndexLinked ξ D D₁ :=
    isIndexLinked_relabelling
      (R := { tet := Equiv.refl _
              num := fun _ => 1
              sign := fun _ => map_one _
              neighbour := fun _ _ => rfl
              gluing := fun t a => by simp })
      (k := c) hM hfree hT hT hE hE hinj₁ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hD
  have hD₁f : D₁.IsFaithful ξ := isFaithful_of_range hM hfree hT hT hinj₁ hD l1.2.1.symm
  have l2 : IsIndexLinked ξ D₁ D₂ :=
    isIndexLinked_twoThree hM hfree hT hT₂' hE hE₂ hinj₁ hinj₂
      (agreesTwoThree_twoThreeMove D₁ D₂ hT.1.1 hT₂'.1.1 o h.old_injective n h.new_injective e O
        hOs O' hO's p h.injective_p hinj₂ hold hnew hkept hinner hinner' houter) hD₁f
  exact (l1.trans l2).trans (D'.isIndexLinked_renumber σ c' hM hfree hT' hE' h.injective' hD'
    hσs).symm

end IsLiftedTwoThree

end SpineCalculus.Development

end
