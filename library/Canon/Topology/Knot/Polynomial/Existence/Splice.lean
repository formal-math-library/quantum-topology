import Canon.Topology.Knot.Polynomial.Existence.Planar

namespace Khovanov.Code.LinkCode.SpliceAux

open Equiv

section reach

variable {α : Type*} (f : Perm α)

/-- `b` is reached from `a` by iterating `f`, every intermediate point satisfying `p`. -/
def Reach (p : α → Prop) (a b : α) : Prop :=
  ∃ n, (f ^ (n + 1)) a = b ∧ ∀ k < n, p ((f ^ (k + 1)) a)

variable {f}

theorem reach_apply (p : α → Prop) (a : α) : Reach f p a (f a) :=
  ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

theorem reach_trans {p : α → Prop} {a b c : α} (h1 : Reach f p a b) (hb : p b)
    (h2 : Reach f p b c) : Reach f p a c := by
  obtain ⟨n, hn, hk⟩ := h1
  obtain ⟨m, hm, hl⟩ := h2
  refine ⟨n + 1 + m, ?_, fun k hk' => ?_⟩
  · rw [← hm, ← hn, ← Perm.mul_apply, ← pow_add, show m + 1 + (n + 1) = n + 1 + m + 1 by omega]
  · rcases lt_trichotomy k n with h | rfl | h
    · exact hk k h
    · rwa [hn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := hl j (by omega)
      rwa [← hn, ← Perm.mul_apply, ← pow_add, show j + 1 + (n + 1) = n + j + 1 + 1 by omega]
        at this

theorem reach_mono {p q : α → Prop} (hpq : ∀ a, q a → p a) {a b : α} (h : Reach f q a b) :
    Reach f p a b := by
  obtain ⟨n, hn, hk⟩ := h
  exact ⟨n, hn, fun k hk' => hpq _ (hk k hk')⟩

theorem reach_sameCycle {p : α → Prop} {a b : α} (h : Reach f p a b) : f.SameCycle a b := by
  obtain ⟨n, hn, -⟩ := h
  exact ⟨(n + 1 : ℕ), by rw [zpow_natCast, hn]⟩

/-- Changing `f` where the walk does not stop. -/
theorem reach_congr {f' : Perm α} {p : α → Prop} {a a' b : α} (h : Reach f p a b)
    (hag : ∀ x, p x → f' x = f x) (ha : f' a' = f a) : Reach f' p a' b := by
  obtain ⟨n, hn, hk⟩ := h
  have key : ∀ k ≤ n, (f' ^ (k + 1)) a' = (f ^ (k + 1)) a := by
    intro k
    induction k with
    | zero => intro _; simpa using ha
    | succ k ih =>
      intro hkn
      rw [pow_succ', Perm.mul_apply, ih (by omega), hag _ (hk k (by omega)), ← Perm.mul_apply,
        ← pow_succ']
  exact ⟨n, (key n le_rfl).trans hn, fun k hkn => by rw [key k hkn.le]; exact hk k hkn⟩

variable {β : Type*} {g : Perm β} {ι : β → α}

/-- Walks of a first-return map lift to walks of `f`. -/
theorem reach_lift {Q P : α → Prop} {P' : β → Prop}
    (hstep : ∀ x, Reach f Q (ι x) (ι (g x))) (hQP : ∀ a, Q a → P a)
    (hP : ∀ x, P' x → P (ι x)) {x y : β} (h : Reach g P' x y) : Reach f P (ι x) (ι y) := by
  obtain ⟨n, rfl, hk⟩ := h
  induction n with
  | zero => simpa using reach_mono hQP (hstep x)
  | succ n ih =>
    refine reach_trans (ih fun k hk' => hk k (by omega)) (hP _ (hk n (by omega))) ?_
    rw [pow_succ' g (n + 1), Perm.mul_apply]
    exact reach_mono hQP (hstep _)

theorem sameCycle_lift [Finite β] [Finite α] {Q : α → Prop}
    (hstep : ∀ x, Reach f Q (ι x) (ι (g x))) (hQ : ∀ x, ¬ Q (ι x)) (hι : Function.Injective ι)
    (x y : β) : g.SameCycle x y ↔ f.SameCycle (ι x) (ι y) := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (reach_sameCycle (hstep _))
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    clear h
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [pow_zero, Perm.one_apply] at hk
        rw [hι hk]
      · obtain ⟨n, hn, hl⟩ := hstep x
        have hkn : n + 1 ≤ k := by
          by_contra hlt
          have := hl (k - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, hk] at this
          exact hQ y this
        have h2 : (f ^ (k - (n + 1))) (ι (g x)) = ι y := by
          rw [← hn, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn, hk]
        exact Perm.sameCycle_apply_left.1 (ih _ (by omega) (g x) h2)

end reach

end Khovanov.Code.LinkCode.SpliceAux

namespace Khovanov.Code.LinkCode.SpliceAux

open Equiv

section orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The orbit of `d` as a finset. -/
def orb (f : Perm α) (d : α) : Finset α := Finset.univ.filter fun e => f.SameCycle d e

theorem orb_eq_iff (f : Perm α) (x y : α) : orb f x = orb f y ↔ f.SameCycle x y := by
  constructor
  · intro h
    have : y ∈ orb f y := by
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]; exact Perm.SameCycle.refl _ _
    rw [← h] at this
    simpa [orb] using this
  · intro h
    ext z
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.symm.trans, h.trans⟩

/-- Points whose orbit lies in `p`. -/
def inside (f : Perm α) (p : α → Prop) [DecidablePred p] : Finset α :=
  Finset.univ.filter fun d => ∀ e, f.SameCycle d e → p e

/-- Number of orbits of `f` inside `p`. -/
def orbitsIn (f : Perm α) (p : α → Prop) [DecidablePred p] : ℕ :=
  ((inside f p).image (orb f)).card

theorem mem_inside {f : Perm α} {p : α → Prop} [DecidablePred p] {d : α} :
    d ∈ inside f p ↔ ∀ e, f.SameCycle d e → p e := by
  simp [inside]

/-- Orbits inside `p` split into those inside `q` and the others. -/
theorem orbitsIn_split (f : Perm α) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (hqp : ∀ a, q a → p a) : orbitsIn f p =
      orbitsIn f q + (((inside f p).filter fun d => d ∉ inside f q).image (orb f)).card := by
  have h1 : (inside f p).filter (· ∈ inside f q) = inside f q := by
    ext d
    simp only [Finset.mem_filter, mem_inside, and_iff_right_iff_imp]
    exact fun h e he => hqp _ (h e he)
  have hX : inside f p = inside f q ∪ (inside f p).filter fun d => d ∉ inside f q := by
    have := (Finset.filter_union_filter_not_eq (· ∈ inside f q) (inside f p)).symm
    rwa [h1] at this
  rw [orbitsIn, orbitsIn]
  conv_lhs => rw [hX]
  rw [Finset.image_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  rintro O hO1 hO2
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.1 hO1
  obtain ⟨d2, hd2, h⟩ := Finset.mem_image.1 hO2
  rw [Finset.mem_filter] at hd2
  rw [orb_eq_iff] at h
  exact hd2.2 (mem_inside.2 fun e he => mem_inside.1 hd1 e (h.symm.trans he))

theorem pow_agree {f f' : Perm α} {q : α → Prop} [DecidablePred q] (h : ∀ a, q a → f' a = f a)
    {d : α} (hd : d ∈ inside f q) (n : ℕ) : (f' ^ n) d = (f ^ n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, h _ (mem_inside.1 hd _ ⟨(n : ℤ), by simp⟩),
      ← Perm.mul_apply, ← pow_succ']

theorem sameCycle_agree {f f' : Perm α} {q : α → Prop} [DecidablePred q]
    (h : ∀ a, q a → f' a = f a) {d : α} (hd : d ∈ inside f q) (e : α) :
    f'.SameCycle d e ↔ f.SameCycle d e := by
  constructor
  · intro he
    obtain ⟨n, -, rfl⟩ := he.exists_pow_eq'
    exact ⟨(n : ℤ), by rw [zpow_natCast, pow_agree h hd]⟩
  · intro he
    obtain ⟨n, -, rfl⟩ := he.exists_pow_eq'
    exact ⟨(n : ℤ), by rw [zpow_natCast, pow_agree h hd]⟩

/-- Permutations agreeing on `q` have the same orbits inside `q`. -/
theorem orbitsIn_congr {f f' : Perm α} {q : α → Prop} [DecidablePred q]
    (h : ∀ a, q a → f' a = f a) : orbitsIn f' q = orbitsIn f q := by
  have h' : ∀ a, q a → f a = f' a := fun a ha => (h a ha).symm
  have hin : inside f' q = inside f q := by
    ext d
    constructor
    · intro hd
      exact mem_inside.2 fun e he => mem_inside.1 hd e ((sameCycle_agree h' hd e).1 he)
    · intro hd
      exact mem_inside.2 fun e he => mem_inside.1 hd e ((sameCycle_agree h hd e).1 he)
  rw [orbitsIn, orbitsIn, hin]
  congr 1
  refine Finset.image_congr fun d hd => ?_
  ext e
  simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
  exact sameCycle_agree h hd e

theorem card_image_eq_of_kernel {β γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (X : Finset β)
    (F : β → γ) (G : β → δ) (h : ∀ x ∈ X, ∀ y ∈ X, F x = F y ↔ G x = G y) :
    (X.image F).card = (X.image G).card := by
  have e1 : (X.image fun x => (F x, G x)).image Prod.fst = X.image F := by
    rw [Finset.image_image]; rfl
  have e2 : (X.image fun x => (F x, G x)).image Prod.snd = X.image G := by
    rw [Finset.image_image]; rfl
  have i1 : Set.InjOn Prod.fst (↑(X.image fun x => (F x, G x)) : Set (γ × δ)) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext hab ((h x hx y hy).1 hab)
  have i2 : Set.InjOn Prod.snd (↑(X.image fun x => (F x, G x)) : Set (γ × δ)) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext ((h x hx y hy).2 hab) hab
  rw [← e1, ← e2, Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]

/-- Orbits of `f` inside `P` meeting the complement of `Q` are the orbits of its first-return
map `g` on that complement inside `P'`. -/
theorem orbitsIn_lift {β : Type*} [Fintype β] [DecidableEq β] {g : Perm β} {ι : β → α}
    (f : Perm α) {Q P : α → Prop} [DecidablePred Q] [DecidablePred P] {P' : β → Prop}
    [DecidablePred P'] (hstep : ∀ x, Reach f Q (ι x) (ι (g x))) (hQ : ∀ x, ¬ Q (ι x))
    (hι : Function.Injective ι) (hrange : ∀ a, ¬ Q a → ∃ x, ι x = a)
    (hQP : ∀ a, Q a → P a) (hP : ∀ x, P' x ↔ P (ι x)) :
    (((inside f P).filter fun d => d ∉ inside f Q).image (orb f)).card = orbitsIn g P' := by
  have hsc := sameCycle_lift hstep hQ hι
  have himg : ((inside f P).filter fun d => d ∉ inside f Q).image (orb f) =
      (inside g P').image fun x => orb f (ι x) := by
    ext O
    simp only [Finset.mem_image, Finset.mem_filter, mem_inside]
    constructor
    · rintro ⟨d, ⟨hdP, hdQ⟩, rfl⟩
      push Not at hdQ
      obtain ⟨e, hde, he⟩ := hdQ
      obtain ⟨x, rfl⟩ := hrange e he
      exact ⟨x, fun y hy => (hP y).2 (hdP _ (hde.trans ((hsc x y).1 hy))),
        (orb_eq_iff _ _ _).2 hde.symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ι x, ⟨fun e he => ?_, ?_⟩, rfl⟩
      · by_cases hq : Q e
        · exact hQP _ hq
        · obtain ⟨y, rfl⟩ := hrange e hq
          exact (hP y).1 (hx y ((hsc x y).2 he))
      · push Not
        exact ⟨ι x, Perm.SameCycle.refl _ _, hQ x⟩
  rw [himg, orbitsIn]
  exact card_image_eq_of_kernel _ _ _ fun x _ y _ => by rw [orb_eq_iff, orb_eq_iff, hsc]

theorem even_card_invol {γ : Type*} [DecidableEq γ] (F : γ → γ) :
    ∀ (n : ℕ) (Y : Finset γ), Y.card = n → (∀ y ∈ Y, F y ∈ Y) → (∀ y ∈ Y, F (F y) = y) →
      (∀ y ∈ Y, F y ≠ y) → Even Y.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hn h1 h2 h3
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    have hFy : F y ∈ Y.erase y := Finset.mem_erase.2 ⟨h3 y hy, h1 y hy⟩
    have hc : ((Y.erase y).erase (F y)).card + 2 = Y.card := by
      rw [Finset.card_erase_of_mem hFy, Finset.card_erase_of_mem hy]
      have := Finset.card_pos.2 ⟨y, hy⟩
      have := Finset.card_pos.2 ⟨F y, hFy⟩
      rw [Finset.card_erase_of_mem hy] at this
      omega
    have hmem : ∀ z, z ∈ (Y.erase y).erase (F y) ↔ z ≠ F y ∧ z ≠ y ∧ z ∈ Y := by
      intro z; simp only [Finset.mem_erase]
    rw [← hc]
    refine (ih _ (by omega) _ rfl (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)).add
      even_two
    · obtain ⟨hz1, hz2, hz3⟩ := (hmem z).1 hz
      refine (hmem _).2 ⟨fun h => hz2 ?_, fun h => hz1 ?_, h1 z hz3⟩
      · rw [← h2 z hz3, h, h2 y hy]
      · rw [← h2 z hz3, h]
    · exact h2 z ((hmem z).1 hz).2.2
    · exact h3 z ((hmem z).1 hz).2.2

/-- Orbits of `a * s` inside `q` come in mirror pairs when `a` and `s` are fixed-point-free
involutions and `s` preserves `q`. -/
theorem even_orbitsIn (a s : Perm α) (q : α → Prop) [DecidablePred q] (ha : ∀ x, a x ≠ x)
    (haa : a * a = 1) (hss : s * s = 1) (hs : ∀ x, q x → s x ≠ x) (hsq : ∀ x, q x → q (s x)) :
    Even (orbitsIn (a * s) q) := by
  set f := a * s with hf
  have hsi : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hss).symm
  have hai : a⁻¹ = a := (eq_inv_of_mul_eq_one_left haa).symm
  have hss' : ∀ x, s (s x) = x := fun x => by rw [← Perm.mul_apply, hss, Perm.one_apply]
  have hconj : ∀ k : ℤ, ∀ x, s ((f ^ k) x) = (f ^ (-k)) (s x) := by
    intro k x
    have h1 : s * f * s⁻¹ = f⁻¹ := by
      rw [hsi, hf, mul_inv_rev, hsi, hai, mul_assoc, mul_assoc, hss, mul_one]
    have h2 : s * f ^ k * s⁻¹ = f ^ (-k) := by rw [← conj_zpow, h1, inv_zpow']
    have h3 : s * f ^ k = f ^ (-k) * s := by rw [← h2, inv_mul_cancel_right]
    rw [← Perm.mul_apply, h3, Perm.mul_apply]
  have hsc1 : ∀ x y, f.SameCycle x y → f.SameCycle (s x) (s y) := by
    rintro x y ⟨k, hk⟩
    exact ⟨-k, by rw [← hconj, hk]⟩
  have hsc : ∀ x y, f.SameCycle (s x) (s y) ↔ f.SameCycle x y := fun x y =>
    ⟨fun h => by simpa [hss'] using hsc1 _ _ h, hsc1 x y⟩
  have horb : ∀ d, orb f (s d) = (orb f d).image s := by
    intro d
    ext e
    simp only [orb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      exact ⟨s e, by rwa [← hsc, hss'], hss' e⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hsc d z).2 hz
  have hin : ∀ d ∈ inside f q, s d ∈ inside f q := by
    intro d hd
    refine mem_inside.2 fun e he => ?_
    rw [← hss' e] at he ⊢
    exact hsq _ (mem_inside.1 hd _ ((hsc _ _).1 he))
  refine even_card_invol (fun O => O.image s) _ _ rfl ?_ ?_ ?_
  · intro O hO
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hO
    exact Finset.mem_image.2 ⟨s d, hin d hd, horb d⟩
  · intro O _
    simp only [Finset.image_image]
    convert Finset.image_id (s := O)
    ext x; simp [hss']
  · intro O hO heq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hO
    rw [← horb, orb_eq_iff] at heq
    obtain ⟨j, hj⟩ := heq.symm
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' j
    · have hx : s ((f ^ k) d) = (f ^ k) d := by
        rw [hconj, ← hj, ← Perm.mul_apply, ← zpow_add, hk]; congr 2; ring
      exact hs _ (mem_inside.1 hd _ ⟨k, rfl⟩) hx
    · have hx : s ((f ^ k) d) = a (s ((f ^ k) d)) := by
        have : s ((f ^ k) d) = f ((f ^ k) d) := by
          rw [hconj, ← hj, ← Perm.mul_apply, ← zpow_add, ← Perm.mul_apply, ← zpow_one_add, hk]
          congr 2; ring
        exact this.trans (by rw [hf, Perm.mul_apply])
      exact ha _ hx.symm

end orbits

end Khovanov.Code.LinkCode.SpliceAux

namespace Khovanov.Code.LinkCode

open SpliceAux

section join

variable (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
  (S' : Finset (M.splice S conn).C)
  (conn' : (M.splice S conn).C × ZMod 4 → (M.splice S conn).C × ZMod 4)

/-- The crossings spliced in the two stages, as crossings of `M`. -/
def joinSet : Finset M.C := S ∪ S'.map (Function.Embedding.subtype fun c => c ∉ S)

/-- A leg of the splice as a leg of the code. -/
def spliceLift (y : (M.splice S conn).C × ZMod 4) : M.C × ZMod 4 := (y.1.1, y.2)

/-- A leg of the code off `S` as a leg of the splice. -/
def spliceDrop (d : M.C × ZMod 4) (h : d.1 ∉ S) : (M.splice S conn).C × ZMod 4 := (⟨d.1, h⟩, d.2)

/-- The joint connection: the effective connection of the first stage on `S`, that of the
second stage on `S'`, the identity elsewhere. -/
def joinConn (d : M.C × ZMod 4) : M.C × ZMod 4 :=
  if h : d.1 ∈ S then M.effConn S conn d
  else M.spliceLift S conn ((M.splice S conn).effConn S' conn' (M.spliceDrop S conn d h))

theorem mem_joinSet_of_mem {c : M.C} (h : c ∈ S) : c ∈ M.joinSet S conn S' :=
  Finset.mem_union_left _ h

theorem mem_joinSet_lift (x : (M.splice S conn).C) : x.1 ∈ M.joinSet S conn S' ↔ x ∈ S' := by
  have hx : x.1 ∉ S := x.2
  have hm := Finset.mem_map' (Function.Embedding.subtype fun c => c ∉ S) (s := S') (a := x)
  constructor
  · intro h
    exact hm.1 ((Finset.mem_union.1 h).resolve_left hx)
  · intro h
    exact Finset.mem_union_right _ (hm.2 h)

theorem spliceLift_injective : Function.Injective (M.spliceLift S conn) := by
  intro x y h
  obtain ⟨⟨a, ha⟩, i⟩ := x
  obtain ⟨⟨b, hb⟩, j⟩ := y
  change (a, i) = (b, j) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem joinConn_of_mem (d : M.C × ZMod 4) (h : d.1 ∈ S) :
    M.joinConn S conn S' conn' d = M.effConn S conn d := dif_pos h

theorem joinConn_lift (y : (M.splice S conn).C × ZMod 4) :
    M.joinConn S conn S' conn' (M.spliceLift S conn y) =
      M.spliceLift S conn ((M.splice S conn).effConn S' conn' y) :=
  dif_neg y.1.2

theorem joinConn_of_not_mem (d : M.C × ZMod 4) (h : d.1 ∉ M.joinSet S conn S') :
    M.joinConn S conn S' conn' d = d := by
  have hS : d.1 ∉ S := fun h' => h (M.mem_joinSet_of_mem S conn S' h')
  have h' : (⟨d.1, hS⟩ : (M.splice S conn).C) ∉ S' := fun h' =>
    h ((M.mem_joinSet_lift S conn S' ⟨d.1, hS⟩).2 h')
  rw [joinConn, dif_neg hS, effConn_of_not_mem _ _ _ _ h']
  rfl

theorem connOK_join : M.ConnOK (M.joinSet S conn S') (M.joinConn S conn S' conn') := by
  intro d hd
  by_cases hS : d.1 ∈ S
  · rw [joinConn_of_mem _ _ _ _ _ _ hS]
    have h1 := (M.effConn_mem S conn d).2 hS
    refine ⟨M.mem_joinSet_of_mem S conn S' h1, ?_, M.effConn_ne S conn d hS⟩
    rw [joinConn_of_mem _ _ _ _ _ _ h1, effConn_effConn]
  · set y : (M.splice S conn).C × ZMod 4 := (⟨d.1, hS⟩, d.2)
    have hd' : d = M.spliceLift S conn y := rfl
    have hy : y.1 ∈ S' := (M.mem_joinSet_lift S conn S' y.1).1 hd
    rw [hd', joinConn_lift]
    refine ⟨(M.mem_joinSet_lift S conn S' _).2 (((M.splice S conn).effConn_mem S' conn' y).2 hy),
      ?_, fun h => (M.splice S conn).effConn_ne S' conn' y hy (M.spliceLift_injective S conn h)⟩
    rw [joinConn_lift, effConn_effConn]

theorem effConn_join (d : M.C × ZMod 4) :
    M.effConn (M.joinSet S conn S') (M.joinConn S conn S' conn') d =
      M.joinConn S conn S' conn' d := by
  by_cases hd : d.1 ∈ M.joinSet S conn S'
  · exact effConn_of_mem _ _ _ (M.connOK_join S conn S' conn') _ hd
  · rw [effConn_of_not_mem _ _ _ _ hd, joinConn_of_not_mem _ _ _ _ _ _ hd]

theorem walk_join_of_mem (d : M.C × ZMod 4) (h : d.1 ∈ S) :
    M.walk (M.joinSet S conn S') (M.joinConn S conn S' conn') d = M.walk S conn d := by
  rw [walk_apply, walk_apply, effConn_join, joinConn_of_mem _ _ _ _ _ _ h]

theorem reach_join_step (y : (M.splice S conn).C × ZMod 4) :
    Reach (M.walk (M.joinSet S conn S') (M.joinConn S conn S' conn')) (fun a => a.1 ∈ S)
      (M.spliceLift S conn y)
      (M.spliceLift S conn ((M.splice S conn).walk S' conn' y)) := by
  set z := (M.splice S conn).effConn S' conn' y
  have h : Reach (M.walk S conn) (fun a => a.1 ∈ S) (M.spliceLift S conn z)
      (M.spliceLift S conn ((M.splice S conn).α z)) :=
    (M.splice_α_eq_iff S conn z _).1 rfl
  refine reach_congr h (fun x hx => M.walk_join_of_mem S conn S' conn' x hx) ?_
  rw [walk_apply, walk_apply, effConn_join, joinConn_lift,
    effConn_of_not_mem _ _ _ _ (show (M.spliceLift S conn z).1 ∉ S from z.1.2)]

/-- Crossings of the two-stage splice as crossings of the joint splice. -/
def joinEquiv : ((M.splice S conn).splice S' conn').C ≃ (M.splice (M.joinSet S conn S')
    (M.joinConn S conn S' conn')).C where
  toFun x := ⟨x.1.1, fun h => x.2 ((M.mem_joinSet_lift S conn S' x.1).1 h)⟩
  invFun c := ⟨⟨c.1, fun h => c.2 (M.mem_joinSet_of_mem S conn S' h)⟩,
    fun h => c.2 ((M.mem_joinSet_lift S conn S' _).2 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem join_α (d : ((M.splice S conn).splice S' conn').C × ZMod 4) :
    (M.splice (M.joinSet S conn S') (M.joinConn S conn S' conn')).α
      (M.joinEquiv S conn S' conn' d.1, d.2) =
      (M.joinEquiv S conn S' conn' (((M.splice S conn).splice S' conn').α d).1,
        (((M.splice S conn).splice S' conn').α d).2) := by
  have h : Reach ((M.splice S conn).walk S' conn') (fun a => a.1 ∈ S') (d.1.1, d.2)
      ((((M.splice S conn).splice S' conn').α d).1.1,
        (((M.splice S conn).splice S' conn').α d).2) :=
    ((M.splice S conn).splice_α_eq_iff S' conn' d _).1 rfl
  have h2 := reach_lift (P := fun a => a.1 ∈ M.joinSet S conn S')
    (M.reach_join_step S conn S' conn') (fun a ha => M.mem_joinSet_of_mem S conn S' ha)
    (fun x hx => (M.mem_joinSet_lift S conn S' x.1).2 hx) h
  exact (M.splice_α_eq_iff _ _ _ _).2 h2

theorem loopOrbits_join : M.loopOrbits (M.joinSet S conn S') (M.joinConn S conn S' conn') =
    M.loopOrbits S conn + (M.splice S conn).loopOrbits S' conn' := by
  have e1 : M.loopOrbits (M.joinSet S conn S') (M.joinConn S conn S' conn') =
      orbitsIn (M.walk (M.joinSet S conn S') (M.joinConn S conn S' conn'))
        (fun a => a.1 ∈ M.joinSet S conn S') := rfl
  have e2 : M.loopOrbits S conn = orbitsIn (M.walk S conn) (fun a => a.1 ∈ S) := rfl
  have e3 : (M.splice S conn).loopOrbits S' conn' =
      orbitsIn ((M.splice S conn).walk S' conn') (fun a => a.1 ∈ S') := rfl
  rw [e1, e2, e3, orbitsIn_split _ (fun a : M.C × ZMod 4 => a.1 ∈ M.joinSet S conn S')
    (fun a : M.C × ZMod 4 => a.1 ∈ S)
    (fun a ha => M.mem_joinSet_of_mem S conn S' ha),
    orbitsIn_congr (fun a ha => M.walk_join_of_mem S conn S' conn' a ha)]
  congr 1
  exact orbitsIn_lift _ (M.reach_join_step S conn S' conn') (fun x => x.1.2)
    (M.spliceLift_injective S conn) (fun a ha => ⟨(⟨a.1, ha⟩, a.2), rfl⟩)
    (fun a ha => M.mem_joinSet_of_mem S conn S' ha)
    (fun x => (M.mem_joinSet_lift S conn S' x.1).symm)

/-- Closed loops inside `S` come in mirror pairs. -/
theorem even_loopOrbits : Even (M.loopOrbits S conn) :=
  even_orbitsIn M.αPerm (M.connPerm S conn) (fun a => a.1 ∈ S) M.α_ne M.αPerm_mul_self
    (M.connPerm_mul_self S conn) (fun x hx => M.effConn_ne S conn x hx)
    (fun x hx => (M.effConn_mem S conn x).2 hx)

theorem free_join : ((M.splice S conn).splice S' conn').free =
    (M.splice (M.joinSet S conn S') (M.joinConn S conn S' conn')).free := by
  change M.free + M.loopOrbits S conn / 2 + (M.splice S conn).loopOrbits S' conn' / 2 =
    M.free + M.loopOrbits (M.joinSet S conn S') (M.joinConn S conn S' conn') / 2
  rw [loopOrbits_join, Nat.add_div_of_dvd_right (even_iff_two_dvd.1 (M.even_loopOrbits S conn)),
    add_assoc]

/-- Splicing in two stages is splicing once: identity on crossings, no turn. -/
def spliceSplice : Iso ((M.splice S conn).splice S' conn')
    (M.splice (M.joinSet S conn S') (M.joinConn S conn S' conn')) where
  e := M.joinEquiv S conn S' conn'
  r _ := 0
  r_even _ := Or.inl rfl
  comm c i := by simpa only [add_zero] using M.join_α S conn S' conn' (c, i)
  free_eq := M.free_join S conn S' conn'

theorem spliceSplice_e (c : ((M.splice S conn).splice S' conn').C) :
    ((M.spliceSplice S conn S' conn').e c).1 = c.1.1 := rfl

theorem spliceSplice_r (c : ((M.splice S conn).splice S' conn').C) :
    (M.spliceSplice S conn S' conn').r c = 0 := rfl

end join

end Khovanov.Code.LinkCode

namespace Khovanov.Code.LinkCode

open SpliceAux

theorem mem_joinSet_iff (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (S' : Finset (M.splice S conn).C) (x : M.C) :
    x ∈ M.joinSet S conn S' ↔ x ∈ S ∨ ∃ h : x ∉ S, (⟨x, h⟩ : (M.splice S conn).C) ∈ S' := by
  by_cases hx : x ∈ S
  · exact ⟨fun _ => Or.inl hx, fun _ => M.mem_joinSet_of_mem S conn S' hx⟩
  · have := M.mem_joinSet_lift S conn S' ⟨x, hx⟩
    exact ⟨fun h => Or.inr ⟨hx, this.1 h⟩, fun h => this.2 (h.resolve_left hx).2⟩

theorem out_effConn {M : LinkCode} (o : M.Orientation) {S : Finset M.C}
    {conn : M.C × ZMod 4 → M.C × ZMod 4} (h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d)
    (d : M.C × ZMod 4) (hd : d.1 ∈ S) : o.out (M.effConn S conn d) = !o.out d := by
  unfold effConn
  by_cases hok : M.ConnOK S conn
  · simp only [hd, hok, if_true]; exact h d hd
  · simp only [hd, hok, if_true, if_false]; exact o.opp d.1 d.2

section join

variable {M : LinkCode} (o : M.Orientation) {S : Finset M.C} {conn : M.C × ZMod 4 → M.C × ZMod 4}
  {S' : Finset (M.splice S conn).C}
  {conn' : (M.splice S conn).C × ZMod 4 → (M.splice S conn).C × ZMod 4}
  (h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d)
  (h' : ∀ d, d.1 ∈ S' → (o.splice S conn h).out (conn' d) = !(o.splice S conn h).out d)

include h h' in
theorem out_joinConn (d : M.C × ZMod 4) (hd : d.1 ∈ M.joinSet S conn S') :
    o.out (M.joinConn S conn S' conn' d) = !o.out d := by
  by_cases hS : d.1 ∈ S
  · rw [joinConn_of_mem _ _ _ _ _ _ hS]; exact out_effConn o h d hS
  · set y : (M.splice S conn).C × ZMod 4 := (⟨d.1, hS⟩, d.2)
    have hd' : d = M.spliceLift S conn y := rfl
    have hy : y.1 ∈ S' := (M.mem_joinSet_lift S conn S' y.1).1 hd
    rw [hd', joinConn_lift]
    exact out_effConn (o.splice S conn h) h' y hy

/-- Oriented splicing in two stages is oriented splicing once. -/
def spliceSpliceO : OIso ((o.splice S conn h).splice S' conn' h')
    (o.splice (M.joinSet S conn S') (M.joinConn S conn S' conn') (out_joinConn o h h')) where
  toIso := M.spliceSplice S conn S' conn'
  out_eq c i := by
    change o.out (c.1.1, i + 0) = o.out (c.1.1, i)
    rw [add_zero]

end join

/-- Oriented splices along the same crossings with the same effective connection. -/
def spliceCongrO {M : LinkCode} (o : M.Orientation) {S T : Finset M.C}
    {conn conn' : M.C × ZMod 4 → M.C × ZMod 4} (hS : ∀ c, c ∈ T ↔ c ∈ S)
    (hc : ∀ d, M.effConn T conn' d = M.effConn S conn d)
    (h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d)
    (h' : ∀ d, d.1 ∈ T → o.out (conn' d) = !o.out d) :
    OIso (o.splice S conn h) (o.splice T conn' h') :=
  OIso.ofLegEquiv (spliceLeg (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) hS conn conn')
    (splice_α_conj (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hS hc)
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (by
      change M.free + _ = M.free + _
      rw [loopOrbits_conj (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hS hc])
    (fun _ => rfl)

theorem effConn_smoothConn (M : LinkCode) (c : M.C) (b : Bool) (d : M.C × ZMod 4) :
    M.effConn {c} (fun d => (d.1, smoothConn b d.2)) d =
      if d.1 = c then (d.1, smoothConn b d.2) else d := by
  split_ifs with h
  · exact effConn_of_mem _ _ _ (M.connOK_smooth c b) _ (by simp [h])
  · exact effConn_of_not_mem _ _ _ _ (by simpa using h)

theorem out_smoothConn (M : LinkCode) (o : M.Orientation) (c : M.C) (d : M.C × ZMod 4)
    (hc : d.1 ∈ ({c} : Finset M.C)) :
    o.out (d.1, smoothConn (decide (M.sign o c = -1)) d.2) = !o.out d := by
  obtain ⟨c', i⟩ := d
  rw [Finset.mem_singleton] at hc
  subst hc
  have h2 : o.out (c', 2) = !o.out (c', 0) := o.opp c' 0
  have h3 : o.out (c', 3) = !o.out (c', 1) := o.opp c' 1
  set u := o.out (c', 0) with hu
  set v := o.out (c', 1) with hv
  have hF : ∀ j, o.out (c', j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = !crossF u v i := by decide
  exact key u v i

theorem mem_joinSet_single (M : LinkCode) (c : M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (g : (M.splice {c} conn).C) (x : M.C) : x ∈ M.joinSet {c} conn {g} ↔ x = c ∨ x = g.1 := by
  rw [mem_joinSet_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.1 h2))
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : x = c
      · exact Or.inl hx
      · exact Or.inr ⟨by simpa using hx, Finset.mem_singleton.2 (Subtype.ext h)⟩

theorem joinConn_smooth_smooth (M : LinkCode) (c : M.C) (b b' : Bool)
    (g : (M.splice {c} fun d => (d.1, smoothConn b d.2)).C) (d : M.C × ZMod 4) :
    M.joinConn {c} (fun d => (d.1, smoothConn b d.2)) {g}
      (fun d => (d.1, smoothConn b' d.2)) d =
      if d.1 = c then (d.1, smoothConn b d.2) else
        if d.1 = g.1 then (d.1, smoothConn b' d.2) else d := by
  by_cases hc : d.1 = c
  · rw [joinConn_of_mem _ _ _ _ _ _ (by simp [hc]), effConn_smoothConn, if_pos hc, if_pos hc]
  · have hc' : d.1 ∉ ({c} : Finset M.C) := by simpa using hc
    have e1 : M.joinConn {c} (fun d => (d.1, smoothConn b d.2)) {g}
        (fun d => (d.1, smoothConn b' d.2)) d =
        M.spliceLift {c} (fun d => (d.1, smoothConn b d.2))
          ((M.splice {c} fun d => (d.1, smoothConn b d.2)).effConn {g}
            (fun d => (d.1, smoothConn b' d.2))
            (M.spliceDrop {c} (fun d => (d.1, smoothConn b d.2)) d hc')) := dif_neg hc'
    refine e1.trans (Eq.trans ?_ (if_neg hc).symm)
    by_cases hg' : d.1 = g.1
    · exact (congrArg (M.spliceLift _ _) (effConn_of_mem _ _ _
        ((M.splice {c} fun d => (d.1, smoothConn b d.2)).connOK_smooth g b') _
        (Finset.mem_singleton.2 (Subtype.ext hg')))).trans (if_pos hg').symm
    · exact (congrArg (M.spliceLift _ _) (effConn_of_not_mem _ _ _ _
        (fun h => hg' (congrArg Subtype.val (Finset.mem_singleton.1 h))))).trans (if_neg hg').symm

end Khovanov.Code.LinkCode

namespace Khovanov.Code.OCode

open LinkCode

/-- Oriented smoothings at different crossings commute. -/
theorem oiso_smooth_smooth (s : OCode) (c g : s.M.C) (hgc : g ≠ c) :
    Nonempty (OIso ((s.smooth c).smooth ⟨g, by simpa using hgc⟩).o
      ((s.smooth g).smooth ⟨c, by simpa using Ne.symm hgc⟩).o) := by
  have hg : g ∉ ({c} : Finset s.M.C) := by simpa using hgc
  have hc : c ∉ ({g} : Finset s.M.C) := by simpa using Ne.symm hgc
  have A := spliceSpliceO s.o (out_smoothConn s.M s.o c)
    (out_smoothConn (s.smooth c).M (s.smooth c).o ⟨g, hg⟩)
  have B := spliceSpliceO s.o (out_smoothConn s.M s.o g)
    (out_smoothConn (s.smooth g).M (s.smooth g).o ⟨c, hc⟩)
  refine ⟨A.trans ((spliceCongrO s.o (fun x => (mem_joinSet_single s.M g _ ⟨c, hc⟩ x).trans
    (or_comm.trans (mem_joinSet_single s.M c _ ⟨g, hg⟩ x).symm)) (fun d => ?_) _ _).trans B.symm)⟩
  refine (effConn_join _ _ _ _ _ d).trans ((joinConn_smooth_smooth _ _ _ _ _ d).trans
    (Eq.trans ?_ ((joinConn_smooth_smooth _ _ _ _ _ d).symm.trans (effConn_join _ _ _ _ _ d).symm)))
  change (if d.1 = g then (d.1, smoothConn (decide (s.sign g = -1)) d.2) else
      if d.1 = c then (d.1, smoothConn (decide (s.sign c = -1)) d.2) else d) =
    (if d.1 = c then (d.1, smoothConn (decide (s.sign c = -1)) d.2) else
      if d.1 = g then (d.1, smoothConn (decide (s.sign g = -1)) d.2) else d)
  by_cases h1 : d.1 = c
  · rw [if_neg (fun h => hgc (h.symm.trans h1)), if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]

end Khovanov.Code.OCode

namespace Khovanov.Code.LinkCode

theorem mem_joinSet_singleton (M : LinkCode) (S : Finset M.C)
    (conn : M.C × ZMod 4 → M.C × ZMod 4) (g : (M.splice S conn).C) (x : M.C) :
    x ∈ M.joinSet S conn {g} ↔ x ∈ S ∨ x = g.1 := by
  rw [mem_joinSet_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.1 h2))
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr ⟨hx, Finset.mem_singleton.2 (Subtype.ext h)⟩

/-- The joint connection of two stages whose connections only renumber legs in place. -/
theorem joinConn_local (M : LinkCode) (S : Finset M.C) (u : ZMod 4 → ZMod 4)
    (hok : M.ConnOK S fun d => (d.1, u d.2)) (S' : Finset (M.splice S fun d => (d.1, u d.2)).C)
    (u' : ZMod 4 → ZMod 4) (hok' : (M.splice S fun d => (d.1, u d.2)).ConnOK S'
      fun d => (d.1, u' d.2)) (d : M.C × ZMod 4) :
    M.joinConn S (fun d => (d.1, u d.2)) S' (fun d => (d.1, u' d.2)) d =
      if d.1 ∈ S then (d.1, u d.2) else
        if d.1 ∈ M.joinSet S (fun d => (d.1, u d.2)) S' then (d.1, u' d.2) else d := by
  by_cases h : d.1 ∈ S
  · exact (joinConn_of_mem _ _ _ _ _ _ h).trans
      ((effConn_of_mem _ _ _ hok _ h).trans (if_pos h).symm)
  · have e1 : M.joinConn S (fun d => (d.1, u d.2)) S' (fun d => (d.1, u' d.2)) d =
        M.spliceLift S (fun d => (d.1, u d.2))
          ((M.splice S fun d => (d.1, u d.2)).effConn S' (fun d => (d.1, u' d.2))
            (M.spliceDrop S (fun d => (d.1, u d.2)) d h)) := dif_neg h
    refine e1.trans (Eq.trans ?_ (if_neg h).symm)
    by_cases h2 : d.1 ∈ M.joinSet S (fun d => (d.1, u d.2)) S'
    · exact (congrArg (M.spliceLift _ _) (effConn_of_mem _ _ _ hok' _
        ((M.mem_joinSet_lift _ _ _ _).1 h2))).trans (if_pos h2).symm
    · exact (congrArg (M.spliceLift _ _) (effConn_of_not_mem _ _ _ _
        (fun h3 => h2 ((M.mem_joinSet_lift _ _ _ _).2 h3)))).trans (if_neg h2).symm

theorem effConn_erase (M : LinkCode) (S : Finset M.C) (d : M.C × ZMod 4) :
    M.effConn S (fun d => (d.1, d.2 + 2)) d = if d.1 ∈ S then (d.1, d.2 + 2) else d := by
  split_ifs with h
  · exact effConn_of_mem _ _ _ (M.connOK_erase S) _ h
  · exact effConn_of_not_mem _ _ _ _ h

end Khovanov.Code.LinkCode

namespace Khovanov.Code.OCode

open LinkCode

/-- Erasing in two stages is erasing once. -/
theorem oiso_erase_erase (s : OCode) (S : Finset s.M.C) (S' : Finset (s.erase S).M.C) :
    Nonempty (OIso ((s.erase S).erase S').o
      (s.erase (S ∪ S'.map (Function.Embedding.subtype _))).o) := by
  have A := spliceSpliceO s.o (S := S) (conn := fun d => (d.1, d.2 + 2)) (S' := S')
    (conn' := fun d => (d.1, d.2 + 2))
    (fun d _ => s.o.opp d.1 d.2) (fun d _ => (s.erase S).o.opp d.1 d.2)
  refine ⟨A.trans (spliceCongrO s.o (fun _ => Iff.rfl) (fun d => ?_) _
    (fun d _ => s.o.opp d.1 d.2))⟩
  refine Eq.trans ?_ ((joinConn_local _ _ (fun i => i + 2) (s.M.connOK_erase S) _
    (fun i => i + 2)
    ((s.erase S).M.connOK_erase S') d).symm.trans (effConn_join _ _ _ _ _ d).symm)
  rw [effConn_erase]
  by_cases h1 : d.1 ∈ S
  · exact (if_pos (Finset.mem_union_left _ h1)).trans (if_pos h1).symm
  · exact (if_neg h1).symm

/-- An oriented smoothing and an erasure at other crossings commute. -/
theorem oiso_smooth_erase (s : OCode) (c : s.M.C) (S' : Finset (s.smooth c).M.C) :
    Nonempty (OIso ((s.smooth c).erase S').o
      ((s.erase (S'.map (Function.Embedding.subtype _))).smooth ⟨c, fun h => by
        obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
        exact x.2 (Finset.mem_singleton.2 hx)⟩).o) := by
  set U := S'.map (Function.Embedding.subtype fun x => x ∉ ({c} : Finset s.M.C)) with hU
  have hcU : c ∉ U := fun h => by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact x.2 (Finset.mem_singleton.2 hx)
  have A := spliceSpliceO s.o (S' := S') (conn' := fun d => (d.1, d.2 + 2))
    (out_smoothConn s.M s.o c) (fun d _ => (s.smooth c).o.opp d.1 d.2)
  have B := spliceSpliceO s.o (S := U) (conn := fun d => (d.1, d.2 + 2))
    (fun d _ => s.o.opp d.1 d.2) (out_smoothConn (s.erase U).M (s.erase U).o ⟨c, hcU⟩)
  have hT1 : ∀ x, x ∈ s.M.joinSet {c} (fun d => (d.1, smoothConn
      (decide (s.M.sign s.o c = -1)) d.2)) S' ↔ x = c ∨ x ∈ U := fun x => by
    change x ∈ _ ∪ _ ↔ _
    rw [Finset.mem_union, Finset.mem_singleton]
  have hT2 : ∀ x, x ∈ s.M.joinSet U (fun d => (d.1, d.2 + 2)) {⟨c, hcU⟩} ↔ x ∈ U ∨ x = c :=
    fun x => mem_joinSet_singleton _ _ _ _ x
  refine ⟨A.trans ((spliceCongrO s.o (fun x => (hT2 x).trans (or_comm.trans (hT1 x).symm))
    (fun d => ?_) _ _).trans B.symm)⟩
  refine (effConn_join _ _ _ _ _ d).trans ((joinConn_local _ _ (fun i => i + 2)
    (s.M.connOK_erase U) _ (smoothConn (decide ((s.erase U).sign ⟨c, hcU⟩ = -1)))
    ((s.erase U).M.connOK_smooth ⟨c, hcU⟩ _) d).trans (Eq.trans ?_
    ((joinConn_local _ _ (smoothConn (decide (s.sign c = -1))) (s.M.connOK_smooth c _) _
      (fun i => i + 2) ((s.smooth c).M.connOK_erase S')
      d).symm.trans (effConn_join _ _ _ _ _ d).symm)))
  by_cases h1 : d.1 = c
  · have h2 : d.1 ∉ U := h1 ▸ hcU
    exact ((if_neg h2).trans (if_pos ((hT2 _).2 (Or.inr h1)))).trans
      (if_pos (Finset.mem_singleton.2 h1)).symm
  · have hc1 : d.1 ∉ ({c} : Finset s.M.C) := fun h => h1 (Finset.mem_singleton.1 h)
    by_cases h2 : d.1 ∈ U
    · exact (if_pos h2).trans ((if_neg hc1).trans (if_pos ((hT1 _).2 (Or.inr h2)))).symm
    · exact ((if_neg h2).trans (if_neg fun h => ((hT2 _).1 h).elim h2 h1)).trans
        ((if_neg hc1).trans (if_neg fun h => ((hT1 _).1 h).elim h1 h2)).symm

end Khovanov.Code.OCode
