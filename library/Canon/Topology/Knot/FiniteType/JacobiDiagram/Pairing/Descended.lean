import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Topology.Knot.FiniteType.JacobiDiagram.GlueIso
import Canon.Topology.Knot.FiniteType.JacobiDiagram.TransportKit
import Canon.Topology.Knot.FiniteType.JacobiDiagram.RelabelKit


noncomputable section

namespace JacobiDiagram

namespace Vacuum

open Classical

variable (R : Type*) [CommRing R]

def inclE : HalfEdge (.twist 0) Empty → HalfEdge (.twist 0) Unit
  | .inner v k => .inner v k
  | .leg y _ => y.elim
  | .foot j _ => j.elim Fin.elim0 Fin.elim0

def dropL : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Empty
  | .inner v k => .inner v k
  | _ => .inner 0 0

theorem dropL_inclE (e : HalfEdge (.twist 0) Empty) : dropL (inclE e) = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · exact j.elim Fin.elim0 Fin.elim0

theorem inclE_dropL {e : HalfEdge (.twist 0) Unit} (h : e.isInner = true) :
    inclE (dropL e) = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · simp [HalfEdge.isInner] at h
  · simp [HalfEdge.isInner] at h

theorem isInner_inclE (e : HalfEdge (.twist 0) Empty) : (inclE e).isInner = true := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · exact j.elim Fin.elim0 Fin.elim0

theorem inclE_injective : Function.Injective inclE :=
  Function.LeftInverse.injective dropL_inclE

theorem pair_mem_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    {x : HalfEdge X Y} (hx : x ∈ D.ends) : D.pair x ∈ D.ends := by
  by_contra h
  have := (D.pair_eq_self (D.pair x)).2 h
  rw [D.pair_pair] at this
  exact (D.pair_eq_self x).1 this.symm hx

def IsVac (D : JacobiDiagram (.twist 0) Unit) : Prop := ∀ e ∈ D.ends, e.isInner = true

theorem legIndices_eq_empty_iff (D : JacobiDiagram (.twist 0) Unit) :
    D.legIndices () = ∅ ↔ IsVac D := by
  constructor
  · intro h e he
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rfl
    · have : n ∈ D.legIndices () := Finset.mem_preimage.2 he
      rw [h] at this
      exact absurd this (Finset.notMem_empty n)
    · exact j.elim Fin.elim0 Fin.elim0
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
    have := h _ (Finset.mem_preimage.1 hn)
    simp [HalfEdge.isInner] at this

theorem isInner_pair {D : JacobiDiagram (.twist 0) Unit} (hD : IsVac D)
    {e : HalfEdge (.twist 0) Unit} (he : e.isInner = true) : (D.pair e).isInner = true := by
  by_cases hm : e ∈ D.ends
  · exact hD _ (pair_mem_ends D hm)
  · rwa [(D.pair_eq_self e).2 hm]

def unlabel (D : JacobiDiagram (.twist 0) Unit) (hD : IsVac D) :
    JacobiDiagram (.twist 0) Empty where
  ends := D.ends.image dropL
  pair e := dropL (D.pair (inclE e))
  pair_pair e := by
    rw [inclE_dropL (isInner_pair hD (isInner_inclE e)), D.pair_pair, dropL_inclE]
  pair_eq_self e := by
    have hmem : e ∈ D.ends.image dropL ↔ inclE e ∈ D.ends := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [inclE_dropL (hD x hx)]
      · exact fun h => ⟨_, h, dropL_inclE e⟩
    rw [hmem, ← D.pair_eq_self]
    constructor
    · intro h
      rw [← inclE_dropL (isInner_pair hD (isInner_inclE e)), h]
    · intro h; rw [h, dropL_inclE]
  inner_mem v k k' h := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
    rw [← inclE_dropL (hD x hx), hxe] at hx
    exact Finset.mem_image.2 ⟨_, D.inner_mem v k k' hx, rfl⟩

theorem mem_unlabel {D : JacobiDiagram (.twist 0) Unit} (hD : IsVac D)
    {e : HalfEdge (.twist 0) Empty} : e ∈ (unlabel D hD).ends ↔ inclE e ∈ D.ends := by
  show e ∈ D.ends.image dropL ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [inclE_dropL (hD x hx)]
  · exact fun h => ⟨_, h, dropL_inclE e⟩

theorem isInner_of_lift {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    {τ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (hτ : ∀ e, inclE (τ e) = σ (inclE e))
    (e : HalfEdge (.twist 0) Unit) : (σ e).isInner = e.isInner := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact (congrArg HalfEdge.isInner (hτ (.inner v k))).symm.trans (isInner_inclE _)
  · cases hs : (σ (.leg y n)).isInner
    · rfl
    · exfalso
      have := hτ (τ.symm (dropL (σ (.leg y n))))
      rw [Equiv.apply_symm_apply, inclE_dropL hs] at this
      have h3 := isInner_inclE (τ.symm (dropL (σ (.leg y n))))
      rw [← σ.injective this] at h3
      simp [HalfEdge.isInner] at h3
  · exact j.elim Fin.elim0 Fin.elim0

theorem isVac_iff {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    (hσ : ∀ e, (σ e).isInner = e.isInner) {D D' : JacobiDiagram (.twist 0) Unit}
    (h : IsRelabel σ D D') : IsVac D ↔ IsVac D' := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  constructor
  · intro hD e he
    rw [← σ.apply_symm_apply e, hσ]
    exact hD _ ((hmem _).1 (by rwa [σ.apply_symm_apply]))
  · intro hD e he
    rw [← hσ]
    exact hD _ ((hmem e).2 he)

theorem isRelabel_unlabel {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)}
    {τ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (hτ : ∀ e, inclE (τ e) = σ (inclE e))
    {D D' : JacobiDiagram (.twist 0) Unit} (h : IsRelabel σ D D') (hD : IsVac D)
    (hD' : IsVac D') : IsRelabel τ (unlabel D hD) (unlabel D' hD') := by
  intro e
  show dropL (D'.pair (inclE (τ e))) = τ (dropL (D.pair (inclE e)))
  apply inclE_injective
  have hi := isInner_pair hD (isInner_inclE e)
  rw [hτ, h, hτ (dropL (D.pair (inclE e))), inclE_dropL hi,
    inclE_dropL (by rw [isInner_of_lift hτ]; exact hi)]

def liftPerm (σ : Equiv.Perm (HalfEdge (.twist 0) Unit)) (hσ : ∀ e, (σ e).isInner = e.isInner) :
    Equiv.Perm (HalfEdge (.twist 0) Empty) where
  toFun e := dropL (σ (inclE e))
  invFun e := dropL (σ.symm (inclE e))
  left_inv e := by
    show dropL (σ.symm (inclE (dropL (σ (inclE e))))) = e
    rw [inclE_dropL (by rw [hσ]; exact isInner_inclE e), Equiv.symm_apply_apply, dropL_inclE]
  right_inv e := by
    have : (σ.symm (inclE e)).isInner = true := by
      rw [← hσ, Equiv.apply_symm_apply]; exact isInner_inclE e
    show dropL (σ (inclE (dropL (σ.symm (inclE e))))) = e
    rw [inclE_dropL this, Equiv.apply_symm_apply, dropL_inclE]

theorem inclE_liftPerm (σ : Equiv.Perm (HalfEdge (.twist 0) Unit))
    (hσ : ∀ e, (σ e).isInner = e.isInner) (e : HalfEdge (.twist 0) Empty) :
    inclE (liftPerm σ hσ e) = σ (inclE e) :=
  inclE_dropL (by rw [hσ]; exact isInner_inclE e)

theorem inclE_swap (a b e : HalfEdge (.twist 0) Empty) :
    inclE (Equiv.swap a b e) = Equiv.swap (inclE a) (inclE b) (inclE e) :=
  inclE_injective.map_swap a b e

theorem transport_eq_single_of_injOn {X X' : TangleSkeleton} {Y Y' : Type*}
    (f : HalfEdge X Y → HalfEdge X' Y') (D : JacobiDiagram X Y) (T : JacobiDiagram X' Y')
    (hinj : Set.InjOn f D.ends) (hT : T.ends = D.ends.image f)
    (hp : ∀ x ∈ D.ends, T.pair (f x) = f (D.pair x)) : transport R f D = .single T 1 := by
  have : Nonempty (HalfEdge X Y) := ⟨.inner 0 0⟩
  unfold transport
  refine ofPairing_eq_single R hT fun e he => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  rw [hinj.leftInvOn_invFunOn hx, hp x hx]

theorem vacuumPart_single (C : JacobiDiagram (.twist 0) Unit) :
    vacuumPart R (.single C 1) = if h : IsVac C then .single (unlabel C h) 1 else 0 := by
  simp only [vacuumPart, Finsupp.linearCombination_single, one_smul]
  by_cases hC : IsVac C
  · rw [dif_pos hC, if_pos ((legIndices_eq_empty_iff C).2 hC)]
    show transport R dropL C = _
    refine transport_eq_single_of_injOn R _ C _ (fun x hx y hy hxy => ?_) ?_ fun x hx => ?_
    · rw [← inclE_dropL (hC x hx), ← inclE_dropL (hC y hy)]
      exact congrArg inclE hxy
    · rw [show (unlabel C hC).ends = C.ends.image dropL from rfl]
      convert rfl
    · show dropL (C.pair (inclE (dropL x))) = dropL (C.pair x)
      rw [inclE_dropL (hC x hx)]
  · rw [dif_neg hC, if_neg fun h => hC ((legIndices_eq_empty_iff C).1 h)]

end Vacuum

variable (R : Type*) [CommRing R]

namespace Swap

def rotPerm (V W : ℕ) : Equiv.Perm ℕ where
  toFun n := if n < V then W + n else if n < V + W then n - V else n
  invFun n := if n < W then V + n else if n < V + W then n - W else n
  left_inv n := by
    dsimp only
    split_ifs <;> omega
  right_inv n := by
    dsimp only
    split_ifs <;> omega

theorem rotPerm_lt {V W v : ℕ} (h : v < V) : rotPerm V W v = W + v :=
  if_pos h

theorem rotPerm_add {V W v : ℕ} (h : v < W) : rotPerm V W (V + v) = v := by
  show (if V + v < V then W + (V + v) else if V + v < V + W then V + v - V else V + v) = v
  rw [if_neg (by omega), if_pos (by omega)]
  omega

def swapPerm (D C : JacobiDiagram (.twist 0) Unit) : Equiv.Perm (HalfEdge (.twist 0) Unit) :=
  vlPerm (rotPerm D.indexBound C.indexBound) (fun _ => 0) (Equiv.refl ℕ)

def swapMatching (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  M.map (Equiv.prodComm ℕ ℕ).toEmbedding

theorem mem_swapMatching {M : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ swapMatching M ↔ p.swap ∈ M := by
  rw [swapMatching, Finset.mem_map_equiv]
  rfl

theorem swapMatching_swapMatching (M : Finset (ℕ × ℕ)) : swapMatching (swapMatching M) = M := by
  ext p
  rw [mem_swapMatching, mem_swapMatching, Prod.swap_swap]

theorem swap_matching {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (hDC : (D.legIndices ()).card = (C.legIndices ()).card)
    (hM : M ⊆ D.legIndices () ×ˢ C.legIndices ()) (hc : M.card = (C.legIndices ()).card)
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) :
    swapMatching M ⊆ C.legIndices () ×ˢ D.legIndices () ∧
      (swapMatching M).card = (D.legIndices ()).card ∧
      Set.InjOn Prod.fst (↑(swapMatching M) : Set (ℕ × ℕ)) ∧
      Set.InjOn Prod.snd (↑(swapMatching M) : Set (ℕ × ℕ)) := by
  refine ⟨fun p hp => ?_, by rw [swapMatching, Finset.card_map, hc, hDC],
    fun a ha b hb e => ?_, fun a ha b hb e => ?_⟩
  · have h := Finset.mem_product.1 (hM (mem_swapMatching.1 hp))
    exact Finset.mem_product.2 ⟨h.2, h.1⟩
  · exact Prod.swap_injective (h₂ (mem_swapMatching.1 ha) (mem_swapMatching.1 hb) e)
  · exact Prod.swap_injective (h₁ (mem_swapMatching.1 ha) (mem_swapMatching.1 hb) e)

theorem fst_onto {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (hDC : (D.legIndices ()).card = (C.legIndices ()).card)
    (hM : M ⊆ D.legIndices () ×ˢ C.legIndices ()) (hc : M.card = (C.legIndices ()).card)
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) :
    ∀ n ∈ D.legIndices (), ∃ p ∈ M, p.1 = n := by
  have himg : M.image Prod.fst = D.legIndices () := Finset.eq_of_subset_of_card_le
    (fun i hi => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
      exact (Finset.mem_product.1 (hM hq)).1)
    (le_of_eq (by rw [Finset.card_image_of_injOn h₁, hc, hDC]))
  intro n hn
  rw [← himg] at hn
  exact Finset.mem_image.1 hn

theorem snd_onto {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (hM : M ⊆ D.legIndices () ×ˢ C.legIndices ()) (hc : M.card = (C.legIndices ()).card)
    (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) :
    ∀ m ∈ C.legIndices (), ∃ p ∈ M, p.2 = m := by
  have himg : M.image Prod.snd = C.legIndices () := Finset.eq_of_subset_of_card_le
    (fun i hi => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
      exact (Finset.mem_product.1 (hM hq)).2)
    (le_of_eq (by rw [Finset.card_image_of_injOn h₂, hc]))
  intro m hm
  rw [← himg] at hm
  exact Finset.mem_image.1 hm

theorem alive_swap {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    {a : HalfEdge (.twist 0) Unit ⊕ HalfEdge (.twist 0) Unit}
    (ha : JacobiWheels.GlueAlive () D C M a) :
    JacobiWheels.GlueAlive () C D (swapMatching M) a.swap := by
  rcases ha with ⟨x, hx, rfl, hp⟩ | ⟨x, hx, rfl, hp⟩
  · exact Or.inr ⟨x, hx, rfl, fun q hq => hp _ (mem_swapMatching.1 hq)⟩
  · exact Or.inl ⟨x, hx, rfl, fun q hq => hp _ (mem_swapMatching.1 hq)⟩

theorem step_swap {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    {a b : HalfEdge (.twist 0) Unit ⊕ HalfEdge (.twist 0) Unit}
    (hab : JacobiWheels.GlueStep () D C M a b) :
    JacobiWheels.GlueStep () C D (swapMatching M) a.swap b.swap := by
  rcases hab with ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩)
  · exact Or.inl ⟨x, hx, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨p.swap, mem_swapMatching.2 hp, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨p.swap, mem_swapMatching.2 hp, Or.inl ⟨rfl, rfl⟩⟩)

theorem reach_swap {D C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    {a b : HalfEdge (.twist 0) Unit ⊕ HalfEdge (.twist 0) Unit}
    (hab : Relation.ReflTransGen (JacobiWheels.GlueStep () D C M) a b) :
    Relation.ReflTransGen (JacobiWheels.GlueStep () C D (swapMatching M)) a.swap b.swap := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (step_swap hbc)

end Swap

end JacobiDiagram
