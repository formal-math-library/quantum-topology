import Canon.Other.Proofs.Lemmas.HopfAlgebra.SlideIdentity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Doubling

/-!
# Evaluating doubled beads

A doubled cycle and one of its parallels joined to a second cycle at a crossing are evaluated as
the cycle and the second cycle with one kink more.

## Main results

* `Canon.BraidBeads.Doubling.double_tprod_const`
* `Canon.BraidBeads.Doubling.cycleTrace_double_slide_left`,
  `Canon.BraidBeads.Doubling.cycleTrace_double_slide_right`
-/

noncomputable section

open scoped TensorProduct
open Function Coalgebra

namespace Canon.BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

omit [CommRing k] [HopfAlgebra k H] in
/-- In a product over a list without repetition with one factor not `1`, that factor remains. -/
theorem prod_map_eq_of_forall_ne {ι M : Type*} [Monoid M] {f : ι → M} :
    ∀ {l : List ι} {p : ι}, l.Nodup → p ∈ l → (∀ q ∈ l, q ≠ p → f q = 1) → (l.map f).prod = f p
  | q :: l, p, hn, hp, h => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [List.prod_eq_one (l := l.map f) fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact h r (.tail _ hr) (ne_of_mem_of_not_mem hr hq), mul_one]
    · rw [h q List.mem_cons_self (ne_of_mem_of_not_mem hp hq).symm, one_mul,
        prod_map_eq_of_forall_ne hn hp fun r hr => h r (.tail _ hr)]

/-- A product of elementary tensors. -/
theorem prod_map_tprod {ι N : Type*} (l : List N) (F : N → ι → H) :
    (l.map fun p => PiTensorProduct.tprod k (F p)).prod =
      PiTensorProduct.tprod k (l.map F).prod := by
  rw [← PiTensorProduct.tprodMonoidHom_apply, map_list_prod, List.map_map]
  rfl

omit [CommRing k] [HopfAlgebra k H] in
theorem listWord_map {ι N : Type*} (l : List N) (e : N → ι) (g : ι → H) :
    listWord (l.map e) g = listWord l (g ∘ e) := by
  simp [listWord, List.map_map]

omit [CommRing k] [HopfAlgebra k H] in
/-- A further factor at the start of a list is the last factor of the product. -/
theorem listWord_cons_mul {ι : Type*} {p : ι} {l : List ι} (g e : ι → H)
    (h : ∀ q ∈ l, e q = 1) : listWord (p :: l) (g * e) = listWord (p :: l) g * e p := by
  rw [listWord_cons, listWord_cons,
    listWord_congr (f := g * e) (g := g) fun q hq => by simp [h q hq],
    Pi.mul_apply, mul_assoc]

/-- The cycles of a permutation with those of two given points first, each from its point. -/
theorem exists_isCycleList {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) {a b : ι}
    (hab : ¬σ.SameCycle a b) :
    ∃ (A B : List ι) (C : List (List ι)), IsCycleList σ ((a :: A) :: (b :: B) :: C) ∧
      ∀ p, σ.SameCycle a p ↔ p ∈ a :: A := by
  classical
  have hhead : ∀ p, ∃ L, orbitList σ p = p :: L := fun p => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (minimalPeriod_pos σ p)
    exact ⟨_, by rw [orbitList, hm, List.range_succ_eq_map, List.map_cons]; rfl⟩
  obtain ⟨A, hA⟩ := hhead a
  obtain ⟨B, hB⟩ := hhead b
  have h := isCycleList_cycleList σ
  have hmem : ∀ {l : List ι}, l ∈ cycleList σ → ∀ {p q : ι}, p ∈ l →
      (q ∈ l ↔ σ.SameCycle p q) := fun hl _ _ hp => by
    rw [(h.isRotated hl hp).mem_iff, mem_orbitList]
  refine ⟨A, B, (cycleList σ).filter fun l => a ∉ l ∧ b ∉ l, ?_, fun p => by
    rw [← hA, mem_orbitList]⟩
  rw [← hA, ← hB]
  refine ⟨List.nodup_flatten.2 ⟨fun l hl => ?_, ?_⟩, fun p => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · simp only [List.mem_cons, List.mem_filter] at hl
    rcases hl with rfl | rfl | ⟨hl, -⟩
    exacts [nodup_orbitList σ a, nodup_orbitList σ b, (List.nodup_flatten.1 h.nodup).1 l hl]
  · simp only [List.pairwise_cons, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, fun l hl p hp hp' => ?_, (List.nodup_flatten.1 h.nodup).2.filter _⟩
    · rintro l (rfl | ⟨hl, ha, -⟩) p hp hp' <;> rw [mem_orbitList] at hp
      · exact hab (hp.trans (mem_orbitList.1 hp').symm)
      · exact ha ((hmem hl hp').2 hp.symm)
    · exact hl.2.2 ((hmem hl.1 hp').2 (mem_orbitList.1 hp).symm)
  · by_cases h₁ : σ.SameCycle a p
    · exact List.mem_flatten.2 ⟨_, List.mem_cons_self, mem_orbitList.2 h₁⟩
    by_cases h₂ : σ.SameCycle b p
    · exact List.mem_flatten.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, mem_orbitList.2 h₂⟩
    obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 (h.mem p)
    refine List.mem_flatten.2 ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_filter.2 ⟨hl, decide_eq_true ⟨fun ha => h₁ ((hmem hl ha).1 hp),
        fun hb => h₂ ((hmem hl hb).1 hp)⟩⟩)), hp⟩
  · simp only [List.mem_cons, List.mem_filter] at hl
    rcases hl with rfl | rfl | ⟨hl, -⟩
    exacts [by simp [hA], by simp [hB], h.ne_nil l hl]
  · simp only [List.mem_cons, List.mem_filter] at hl
    rcases hl with rfl | rfl | ⟨hl, -⟩
    exacts [orbitList_map σ a, orbitList_map σ b, h.map_eq l hl]

namespace Doubling

variable {n : ℕ} {κ : Type*} [DecidableEq κ] (d : Doubling n κ)

/-- Names for all strands and parallels. -/
def IsSurjective : Prop :=
  ∀ r, ∃ p, r = d.first p ∨ d.doubled p = true ∧ r = d.second p

theorem double_tprod_const {g : H} (hg : IsGroupLikeElem k g) (hd : d.IsSurjective) :
    d.double k H (PiTensorProduct.tprod k fun _ => g) = PiTensorProduct.tprod k fun _ => g := by
  let e : Fin n → κ → H := fun p =>
    if d.doubled p then Pi.mulSingle (d.first p) g * Pi.mulSingle (d.second p) g
    else Pi.mulSingle (d.first p) g
  have he : ∀ p, d.bead k H p g = PiTensorProduct.tprodMonoidHom k (e p) := fun p => by
    by_cases hp : d.doubled p
    · rw [d.bead_of_doubled hp, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        hg.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul, single_eq_tprod, single_eq_tprod,
        PiTensorProduct.tprod_mul_tprod]
      simp only [e, if_pos hp]
      rfl
    · rw [d.bead_of_not_doubled hp, single_eq_tprod]
      simp only [e, if_neg hp]
      rfl
  rw [double_tprod, List.ofFn_eq_map, List.map_congr_left fun p _ => he p]
  simp only [PiTensorProduct.tprodMonoidHom_apply]
  rw [prod_map_tprod]
  refine congrArg (PiTensorProduct.tprod k) (funext fun r => ?_)
  rw [Pi.list_prod_apply, List.map_map]
  obtain ⟨p, hr⟩ := hd r
  rw [prod_map_eq_of_forall_ne (List.nodup_finRange n) (List.mem_finRange p) fun q _ hq => ?_]
  · rcases hr with rfl | ⟨hp, rfl⟩
    · by_cases hp : d.doubled p <;> simp [e, hp, d.first_ne_second p p]
    · simp [e, hp, (d.first_ne_second p p hp).symm]
  · rcases hr with rfl | ⟨hp, rfl⟩
    · have h₁ : d.first p ≠ d.first q := fun h => hq (d.first_injective h).symm
      by_cases hq' : d.doubled q
      · simp [e, hq', h₁, d.first_ne_second p q hq']
      · simp [e, hq', h₁]
    · have h₁ : d.second p ≠ d.first q := (d.first_ne_second q p hp).symm
      by_cases hq' : d.doubled q
      · have h₂ : d.second p ≠ d.second q := fun h => hq (d.second_injOn hp hq' h).symm
        simp [e, hq', h₁, h₂]
      · simp [e, hq', h₁]

variable {R : H ⊗[k] H} {v : H} {μ : H →ₗ[k] k}

omit [DecidableEq κ] in
/-- Tensors on the doubled strands in place of the doubled beads: it is enough to evaluate
elementary ones. -/
theorem map_mul_prod_eq {M N : Type*} [AddCommGroup M] [Module k M]
    (L : N → H ⊗[k] H →ₗ[k] ⨂[k] _ : κ, H) (Ψ : (⨂[k] _ : κ, H) →ₗ[k] M) :
    ∀ (l : List N) (g : N → H ⊗[k] H) (E : ⨂[k] _ : κ, H) (Θ : H ⊗[k] H →ₗ[k] M),
      l.Nodup →
      (∀ x y : N → H, Ψ (E * (l.map fun p => L p (x p ⊗ₜ[k] y p)).prod) =
        Θ (listWord l x ⊗ₜ[k] listWord l y)) →
      Ψ (E * (l.map fun p => L p (g p)).prod) = Θ (listWord l g)
  | [], g, E, Θ, _, h => by
    simpa [Algebra.TensorProduct.one_def] using h 1 1
  | p :: l, g, E, Θ, hn, h => by
    classical
    obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
    simp only [List.map_cons, List.prod_cons, listWord_cons, ← mul_assoc] at h ⊢
    generalize g p = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine (map_mul_prod_eq L Ψ l g (E * L p (a ⊗ₜ[k] b))
        (Θ ∘ₗ LinearMap.mulRight k (a ⊗ₜ[k] b)) hn fun x y => ?_).trans rfl
      have := h (update x p a) (update y p b)
      rw [update_self, update_self,
        listWord_congr (f := update x p a) (g := x) fun r hr =>
          update_of_ne (ne_of_mem_of_not_mem hr hp) _ _,
        listWord_congr (f := update y p b) (g := y) fun r hr =>
          update_of_ne (ne_of_mem_of_not_mem hr hp) _ _,
        List.map_congr_left (g := fun r => L r (x r ⊗ₜ[k] y r)) fun r hr => by
          rw [update_of_ne (ne_of_mem_of_not_mem hr hp),
            update_of_ne (ne_of_mem_of_not_mem hr hp)]] at this
      rw [this]
      simp
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]

/-- An elementary tensor, doubled and evaluated, when the elementary evaluations factor through a
pair of products along the doubled strands. -/
theorem map_double_tprod {M : Type*} [AddCommGroup M] [Module k M] {l : List (Fin n)}
    (hl : l.Nodup) (hd : ∀ p, d.doubled p = true ↔ p ∈ l) (f : Fin n → H)
    (Ψ : (⨂[k] _ : κ, H) →ₗ[k] M) (Θ : H ⊗[k] H →ₗ[k] M)
    (h : ∀ g : κ → H, (∀ p, p ∉ l → g (d.first p) = f p) →
      Ψ (PiTensorProduct.tprod k g) =
        Θ (listWord l (g ∘ d.first) ⊗ₜ[k] listWord l (g ∘ d.second))) :
    Ψ (d.double k H (PiTensorProduct.tprod k f)) = Θ (comul (R := k) (listWord l f)) := by
  classical
  let f₀ : Fin n → H := fun p => if p ∈ l then 1 else f p
  have hsplit : PiTensorProduct.tprod k f = PiTensorProduct.tprod k f₀ *
      (l.map fun p => single k p (f p)).prod := by
    simp only [single_eq_tprod]
    rw [prod_map_tprod, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun r => ?_)
    rw [Pi.mul_apply, Pi.list_prod_apply, List.map_map]
    by_cases hr : r ∈ l
    · rw [prod_map_eq_of_forall_ne hl hr fun q _ hq => by simp [hq.symm]]
      simp [f₀, hr]
    · rw [List.prod_eq_one fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        simp [ne_of_mem_of_not_mem hq hr |>.symm]]
      simp [f₀, hr]
  let L : Fin n → H ⊗[k] H →ₗ[k] ⨂[k] _ : κ, H := fun p => legs k (d.first p) (d.second p)
  have hbead : ∀ p ∈ l, d.bead k H p (f p) = L p (comul (R := k) (f p)) := fun p hp => by
    rw [d.bead_of_doubled ((hd p).2 hp), AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) (f p) using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L]
    | add a b ha hb => simp [L, ha, hb]
  have hlist : listWord l (fun p => comul (R := k) (f p)) = comul (R := k) (listWord l f) := by
    rw [← Bialgebra.comulAlgHom_apply, listWord, listWord, map_list_prod, List.map_reverse,
      List.map_map]
    rfl
  rw [hsplit, map_mul, map_list_prod, List.map_map,
    List.map_congr_left (g := fun p => L p (comul (R := k) (f p))) fun p hp => by
      rw [comp_apply, double_single, hbead p hp], ← hlist]
  refine map_mul_prod_eq L Ψ l _ _ Θ hl fun x y => ?_
  -- the elementary tensor
  have hE : d.double k H (PiTensorProduct.tprod k f₀) =
      PiTensorProduct.tprod k
        ((List.finRange n).map fun p => Pi.mulSingle (d.first p) (f₀ p)).prod := by
    rw [double_tprod, List.ofFn_eq_map, ← PiTensorProduct.tprodMonoidHom_apply, map_list_prod,
      List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    by_cases hp : p ∈ l
    · simp [f₀, hp, PiTensorProduct.one_def]
    · rw [d.bead_of_not_doubled fun h => hp ((hd p).1 h)]
      rfl
  have hP : (l.map fun p => L p (x p ⊗ₜ[k] y p)).prod =
      PiTensorProduct.tprod k (l.map fun p => Pi.mulSingle (M := fun _ : κ => H) (d.first p) (x p) *
        Pi.mulSingle (M := fun _ : κ => H) (d.second p) (y p)).prod := by
    rw [← PiTensorProduct.tprodMonoidHom_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    simp only [L, legs_tmul, single_eq_tprod, PiTensorProduct.tprod_mul_tprod]
    rfl
  rw [hE, hP, PiTensorProduct.tprod_mul_tprod]
  set g := ((List.finRange n).map fun p => Pi.mulSingle (d.first p) (f₀ p)).prod *
    (l.map fun p => Pi.mulSingle (M := fun _ : κ => H) (d.first p) (x p) *
      Pi.mulSingle (M := fun _ : κ => H) (d.second p) (y p)).prod
  have g₀ : ∀ p, (((List.finRange n).map fun p =>
      Pi.mulSingle (M := fun _ : κ => H) (d.first p) (f₀ p)).prod) (d.first p) = f₀ p := fun p => by
    rw [Pi.list_prod_apply, List.map_map,
      prod_map_eq_of_forall_ne (List.nodup_finRange n) (List.mem_finRange p) fun q _ hq => by
        simp [show d.first p ≠ d.first q from fun e => hq (d.first_injective e).symm]]
    simp
  have gx : ∀ p ∈ l, g (d.first p) = x p := fun p hp => by
    simp only [g, Pi.mul_apply]
    rw [g₀, Pi.list_prod_apply, List.map_map,
      prod_map_eq_of_forall_ne hl hp fun q hq hne => by
        simp [show d.first p ≠ d.first q from fun e => hne (d.first_injective e).symm,
          d.first_ne_second p q ((hd q).2 hq)]]
    simp [f₀, hp, d.first_ne_second p p ((hd p).2 hp)]
  have gy : ∀ p ∈ l, g (d.second p) = y p := fun p hp => by
    have hdp := (hd p).2 hp
    simp only [g, Pi.mul_apply]
    rw [Pi.list_prod_apply, List.map_map, List.prod_eq_one fun z hz => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hz
      simp [(d.first_ne_second q p hdp).symm], one_mul, Pi.list_prod_apply, List.map_map,
      prod_map_eq_of_forall_ne hl hp fun q hq hne => by
        simp [(d.first_ne_second q p hdp).symm,
          show d.second p ≠ d.second q from fun e =>
            hne (d.second_injOn hdp ((hd q).2 hq) e).symm]]
    simp [(d.first_ne_second p p hdp).symm]
  rw [h g fun p hp => ?_, listWord_congr (f := g ∘ d.first) (g := x) gx,
    listWord_congr (f := g ∘ d.second) (g := y) gy]
  simp only [g, Pi.mul_apply]
  rw [g₀, Pi.list_prod_apply, List.map_map, List.prod_eq_one fun z hz => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    simp [show d.first p ≠ d.first q from fun e => hp (d.first_injective e ▸ hq),
      d.first_ne_second p q ((hd q).2 hq)]]
  simp [f₀, hp]

variable {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm κ} {i j : Fin n}
  {I J : List (Fin n)} {C : List (List (Fin n))}

omit [DecidableEq κ] in
/-- Lists of the cycles after doubling, when two lists hold the parallels of the doubled cycle and
the cycle joined to one of them. -/
theorem isCycleList_doubled (hC : IsCycleList σ ((j :: J) :: (i :: I) :: C))
    (hd : ∀ p, d.doubled p = true ↔ p ∈ j :: J) (hs : d.IsSurjective)
    (hC' : ∀ l ∈ C, ∀ p ∈ l, τ (d.first p) = d.first (σ p)) {m c : List κ} (hm : m ≠ [])
    (hc : c ≠ []) (hmm : m.map τ = m.rotate 1) (hcc : c.map τ = c.rotate 1)
    (hp : (m ++ c).Perm
      ((i :: I).map d.first ++ (j :: J).map d.first ++ (j :: J).map d.second)) :
    IsCycleList τ (m :: c :: C.map (List.map d.first)) := by
  classical
  have hperm : (m :: c :: C.map (List.map d.first)).flatten.Perm
      ((((j :: J) :: (i :: I) :: C).flatten.map d.first) ++ (j :: J).map d.second) := by
    simp only [List.flatten_cons, List.map_append, ← List.map_flatten, ← List.append_assoc]
    refine (hp.append_right _).trans (List.perm_iff_count.2 fun r => ?_)
    simp only [List.count_append]
    omega
  refine ⟨hperm.nodup_iff.2 ?_, fun r => hperm.mem_iff.2 ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have hn : (j :: J).Nodup := (List.nodup_flatten.1 hC.nodup).1 _ List.mem_cons_self
    refine List.nodup_append.2 ⟨hC.nodup.map d.first_injective,
      (List.nodup_map_iff_inj_on hn).2 fun p hp q hq e => d.second_injOn ((hd p).2 hp)
        ((hd q).2 hq) e, fun r hr r' hr' e => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
    exact d.first_ne_second p q ((hd q).2 hq) e
  · obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs r
    · exact List.mem_append_left _ (List.mem_map.2 ⟨p, hC.mem p, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨p, (hd p).1 hp, rfl⟩)
  · simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | rfl | ⟨l, hl, rfl⟩
    · exact hm
    · exact hc
    · simpa using hC.ne_nil l (.tail _ (.tail _ hl))
  · simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | rfl | ⟨l, hl, rfl⟩
    · exact hmm
    · exact hcc
    · rw [← List.map_rotate, ← hC.map_eq l (.tail _ (.tail _ hl)), List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => hC' l hl p hp

omit [DecidableEq κ] in
/-- A cycle carried by `e`, with the successor of its last place `X`. -/
theorem map_cycle {p : Fin n} {l : List (Fin n)} (hl : (p :: l).map σ = l ++ [p])
    {e : Fin n → κ} {E : Fin n → κ} {X : κ} (hτ : ∀ r ∈ p :: l, τ (e r) = E (σ r))
    (hE : ∀ r ∈ l, E r = e r) (hX : E p = X) :
    ((p :: l).map e).map τ = l.map e ++ [X] := by
  rw [List.map_map, List.map_congr_left (f := τ ∘ e) (g := E ∘ σ) hτ, ← List.map_map, hl,
    List.map_append, List.map_congr_left hE, List.map_singleton, hX]

/-- An elementary tensor along a doubled and a joined cycle. -/
theorem cycleTrace_tprod_doubled [Fintype κ] (hμ : ∀ a b, μ (a * b) = μ (b * a)) {m c : List κ}
    (hC : IsCycleList τ (m :: c :: C.map (List.map d.first))) (g e : κ → H)
    (he : ∀ l ∈ C, ∀ p ∈ l, e (d.first p) = 1) :
    cycleTrace μ τ (PiTensorProduct.tprod k (g * e)) =
      μ (listWord m (g * e)) * μ (listWord c (g * e)) * listsValue μ C (g ∘ d.first) := by
  rw [hC.cycleTrace_eq hμ, listsValue_cons, listsValue_cons, mul_assoc]
  congr 2
  simp only [listsValue, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l hl => congrArg μ ?_)
  rw [listWord_map]
  exact listWord_congr fun p hp => by simp [he l hl p hp]

omit [DecidableEq κ] in
/-- The lists of two cycles and the rest: each list from its point, all disjoint. -/
theorem exists_slideLists (hij : ¬σ.SameCycle j i)
    (hd : ∀ p, d.doubled p = true ↔ σ.SameCycle j p) :
    ∃ (J I : List (Fin n)) (C : List (List (Fin n))),
      IsCycleList σ ((j :: J) :: (i :: I) :: C) ∧ (∀ p, d.doubled p = true ↔ p ∈ j :: J) ∧
        (j :: J).Nodup ∧ (i :: I).Nodup ∧ (∀ p ∈ j :: J, p ∉ i :: I) ∧
        (∀ l ∈ C, ∀ p ∈ l, p ∉ j :: J ∧ p ≠ i ∧ σ p ≠ i ∧ σ p ≠ j) ∧
        (j :: J).map σ = J ++ [j] ∧ (i :: I).map σ = I ++ [i] := by
  obtain ⟨J, I, C, hC, hmem⟩ := exists_isCycleList σ hij
  have hn := List.nodup_flatten.1 hC.nodup
  have h := hn.2
  simp only [List.pairwise_cons, List.forall_mem_cons] at h
  have hJ := hC.map_eq _ List.mem_cons_self
  have hI := hC.map_eq _ (.tail _ List.mem_cons_self)
  rw [List.rotate_cons_succ, List.rotate_zero] at hJ hI
  refine ⟨J, I, C, hC, fun p => (hd p).trans (hmem p), hn.1 _ List.mem_cons_self,
    hn.1 _ (.tail _ List.mem_cons_self), fun p hp hp' => h.1.1 hp hp', fun l hl p hp => ?_, hJ, hI⟩
  have hσp : σ p ∈ l :=
    List.mem_rotate.1 (hC.map_eq l (.tail _ (.tail _ hl)) ▸ List.mem_map_of_mem hp)
  exact ⟨fun hp' => h.1.2 l hl hp' hp, fun e => h.2.1 l hl List.mem_cons_self (e ▸ hp),
    fun e => h.2.1 l hl List.mem_cons_self (e ▸ hσp),
    fun e => h.1.2 l hl List.mem_cons_self (e ▸ hσp)⟩

omit [DecidableEq κ] in
/-- The value of two crossing cycles with a bead `c` on the second. -/
theorem cycleTrace_tprod_crossing (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (hC : IsCycleList σ ((j :: J) :: (i :: I) :: C)) (f : Fin n → H) (a b c : H) :
    cycleTrace μ σ (PiTensorProduct.tprod k f * single k i c * legs k j i (a ⊗ₜ[k] b)) =
      μ (listWord (j :: J) f * a) * μ (listWord (i :: I) f * c * b) * listsValue μ C f := by
  have hn := List.nodup_flatten.1 hC.nodup
  have h := hn.2
  simp only [List.pairwise_cons, List.forall_mem_cons] at h
  have hji : j ≠ i := fun e => h.1.1 List.mem_cons_self (e ▸ List.mem_cons_self)
  rw [legs_tmul, single_eq_tprod, single_eq_tprod, single_eq_tprod]
  simp only [PiTensorProduct.tprod_mul_tprod, hC.cycleTrace_eq hμ, listsValue_cons, mul_assoc]
  rw [listWord_cons_mul f _ fun q hq => by
      simp [ne_of_mem_of_not_mem hq (List.nodup_cons.1 (hn.1 _ List.mem_cons_self)).1,
        show q ≠ i from fun e => h.1.1 (.tail _ hq) (e ▸ List.mem_cons_self)],
    listWord_cons_mul f _ fun q hq => by
      simp [ne_of_mem_of_not_mem hq (List.nodup_cons.1 (hn.1 _ (.tail _ List.mem_cons_self))).1,
        show q ≠ j from fun e => h.1.1 List.mem_cons_self (e ▸ .tail _ hq)],
    listsValue_congr (f := f * _) (g := f) fun q hq => by
      obtain ⟨l, hl, hq⟩ := List.mem_flatten.1 hq
      simp [show q ≠ i from fun e => h.2.1 l hl List.mem_cons_self (e ▸ hq),
        show q ≠ j from fun e => h.1.2 l hl List.mem_cons_self (e ▸ hq)]]
  simp [hji, hji.symm]

variable (hv : IsRibbonElement R v) [Fintype κ]

include hv

/-- A doubled cycle with one parallel closing up by itself from the first leg of a crossing, the
other joined to the cycle with the second leg. -/
theorem cycleTrace_double_slide_left (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (hl : ∀ z, leftHit μ z = μ z • HopfAlgebra.antipode k (balancedElement hv))
    (hij : ¬σ.SameCycle j i) (hd : ∀ p, d.doubled p = true ↔ σ.SameCycle j p)
    (hs : d.IsSurjective)
    (hτ₁ : ∀ p, τ (d.first p) = Equiv.swap (d.second j) (d.first i) (d.first (σ p)))
    (hτ₂ : ∀ p, d.doubled p = true →
      τ (d.second p) = Equiv.swap (d.second j) (d.first i) (d.second (σ p)))
    (F : ⨂[k] _ : Fin n, H) :
    cycleTrace μ τ (d.double k H F * legs k (d.first j) (d.first i) R) =
      cycleTrace μ σ (F * single k i v * legs k j i R) := by
  obtain ⟨J, I, C, hC, hdJ, hnJ, hnI, hJI, hrest, hJ, hI⟩ := d.exists_slideLists hij hd
  have hdj : d.doubled j = true := (hdJ j).2 List.mem_cons_self
  obtain ⟨hjJ, -⟩ := List.nodup_cons.1 hnJ
  obtain ⟨hiI, -⟩ := List.nodup_cons.1 hnI
  have hji : j ≠ i := fun e => hJI j List.mem_cons_self (e ▸ List.mem_cons_self)
  set T := Equiv.swap (d.second j) (d.first i)
  have hT₁ : ∀ r, r ≠ i → T (d.first r) = d.first r := fun r hr =>
    Equiv.swap_apply_of_ne_of_ne (d.first_ne_second r j hdj) (d.first_injective.ne hr)
  have hT₂ : ∀ r, d.doubled r = true → r ≠ j → T (d.second r) = d.second r := fun r hr hrj =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hrj (d.second_injOn hr hdj e))
      (d.first_ne_second i r hr).symm
  have hcyc : IsCycleList τ (((i :: I).map d.first ++ (j :: J).map d.second) ::
      (j :: J).map d.first :: C.map (List.map d.first)) := by
    refine d.isCycleList_doubled hC hdJ hs
      (fun l hl p hp => (hτ₁ p).trans (hT₁ _ (hrest l hl p hp).2.2.1)) (by simp) (by simp) ?_ ?_
      (List.perm_iff_count.2 fun r => by simp only [List.count_append]; omega)
    · rw [List.map_append,
        map_cycle hI (E := T ∘ d.first) (fun r _ => hτ₁ r)
          (fun r hr => hT₁ r (ne_of_mem_of_not_mem hr hiI)) (X := d.second j)
          (Equiv.swap_apply_right _ _),
        map_cycle hJ (E := T ∘ d.second) (fun r hr => hτ₂ r ((hdJ r).2 hr))
          (fun r hr => hT₂ r ((hdJ r).2 (.tail _ hr)) (ne_of_mem_of_not_mem hr hjJ))
          (X := d.first i) (Equiv.swap_apply_left _ _)]
      simp [List.rotate_cons_succ]
    · rw [map_cycle hJ (E := T ∘ d.first) (fun r _ => hτ₁ r)
        (fun r hr => hT₁ r fun e => hJI r (.tail _ hr) (e ▸ List.mem_cons_self))
        (X := d.first j) (hT₁ j hji)]
      simp [List.rotate_cons_succ]
  induction F using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, smul_mul_assoc]
    congr 1
    obtain ⟨s, hs'⟩ := exists_sum_tmul R
    let A := listWord (i :: I) f
    let Θ : H ⊗[k] H →ₗ[k] k := listsValue μ C f • ∑ e ∈ s,
      (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (μ ∘ₗ LinearMap.mulRight k e.1)
        (μ ∘ₗ LinearMap.mulRight k (A * e.2))
    have key := d.map_double_tprod hnJ hdJ f
      (cycleTrace μ τ ∘ₗ LinearMap.mulRight k (legs k (d.first j) (d.first i) R)) Θ fun g hg => ?_
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at key
      rw [key]
      simp only [Θ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, smul_eq_mul, hv.sum_slide_left hs' hl hμ]
      rw [Finset.mul_sum, hs', map_sum, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => by
        rw [cycleTrace_tprod_crossing hμ hC, mul_comm]
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Θ, LinearMap.smul_apply,
        LinearMap.sum_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        smul_eq_mul]
      rw [hs', map_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [legs_tmul, single_eq_tprod, single_eq_tprod, PiTensorProduct.tprod_mul_tprod,
        PiTensorProduct.tprod_mul_tprod, d.cycleTrace_tprod_doubled hμ hcyc g _ fun l hl p hp => by
          simp [d.first_injective.ne (hrest l hl p hp).2.1,
            d.first_injective.ne (show p ≠ j from fun h =>
              (hrest l hl p hp).1 (h ▸ List.mem_cons_self))],
        listWord_append]
      simp only [List.map_cons]
      rw [listWord_congr (l := d.second j :: J.map d.second) (g := g) fun r hr => by
          rw [← List.map_cons] at hr
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [(d.first_ne_second i p ((hdJ p).2 hp)).symm,
            (d.first_ne_second j p ((hdJ p).2 hp)).symm],
        listWord_cons_mul g _ fun r hr => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [d.first_injective.ne (ne_of_mem_of_not_mem hp hiI),
            d.first_injective.ne
              (show p ≠ j from fun h => hJI j List.mem_cons_self (h ▸ .tail _ hp))],
        listWord_cons_mul g _ fun r hr => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [d.first_injective.ne (ne_of_mem_of_not_mem hp hjJ),
            d.first_injective.ne
              (show p ≠ i from fun h => hJI p (.tail _ hp) (h ▸ List.mem_cons_self))],
        ← List.map_cons, ← List.map_cons, ← List.map_cons, listWord_map, listWord_map,
        listWord_map, listWord_congr (l := i :: I) (f := g ∘ d.first) (g := f)
          fun p hp => hg p fun hp' => hJI p hp' hp,
        listsValue_congr (f := g ∘ d.first) (g := f) fun p hp => hg p fun hp' => by
          obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
          exact (hrest l hl p hp).1 hp']
      simp [A, d.first_injective.ne hji, d.first_injective.ne hji.symm, mul_comm]

/-- A doubled cycle with one parallel joined to the cycle from the second leg of a crossing, the
other closing up by itself with the first leg. -/
theorem cycleTrace_double_slide_right (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (hr : ∀ z, rightHit μ z = μ z • balancedElement hv)
    (hij : ¬σ.SameCycle j i) (hd : ∀ p, d.doubled p = true ↔ σ.SameCycle j p)
    (hs : d.IsSurjective)
    (hτ₁ : ∀ p, τ (d.first p) = Equiv.swap (d.first j) (d.first i) (d.first (σ p)))
    (hτ₂ : ∀ p, d.doubled p = true →
      τ (d.second p) = Equiv.swap (d.first j) (d.first i) (d.second (σ p)))
    (F : ⨂[k] _ : Fin n, H) :
    cycleTrace μ τ (d.double k H F * legs k (d.second j) (d.first j) R) =
      cycleTrace μ σ (F * single k i v * legs k j i R) := by
  obtain ⟨J, I, C, hC, hdJ, hnJ, hnI, hJI, hrest, hJ, hI⟩ := d.exists_slideLists hij hd
  have hdj : d.doubled j = true := (hdJ j).2 List.mem_cons_self
  obtain ⟨hjJ, -⟩ := List.nodup_cons.1 hnJ
  obtain ⟨hiI, -⟩ := List.nodup_cons.1 hnI
  have hji : j ≠ i := fun e => hJI j List.mem_cons_self (e ▸ List.mem_cons_self)
  set T := Equiv.swap (d.first j) (d.first i)
  have hT₁ : ∀ r, r ≠ j → r ≠ i → T (d.first r) = d.first r := fun r hrj hri =>
    Equiv.swap_apply_of_ne_of_ne (d.first_injective.ne hrj) (d.first_injective.ne hri)
  have hT₂ : ∀ r, d.doubled r = true → T (d.second r) = d.second r := fun r hr' =>
    Equiv.swap_apply_of_ne_of_ne (d.first_ne_second j r hr').symm (d.first_ne_second i r hr').symm
  have hcyc : IsCycleList τ (((j :: J).map d.first ++ (i :: I).map d.first) ::
      (j :: J).map d.second :: C.map (List.map d.first)) := by
    refine d.isCycleList_doubled hC hdJ hs
      (fun l hl p hp => (hτ₁ p).trans (hT₁ _ (hrest l hl p hp).2.2.2 (hrest l hl p hp).2.2.1))
      (by simp) (by simp) ?_ ?_
      (List.perm_iff_count.2 fun r => by simp only [List.count_append]; omega)
    · rw [List.map_append,
        map_cycle hJ (E := T ∘ d.first) (fun r _ => hτ₁ r)
          (fun r hr => hT₁ r (ne_of_mem_of_not_mem hr hjJ)
            fun e => hJI r (.tail _ hr) (e ▸ List.mem_cons_self))
          (X := d.first i) (Equiv.swap_apply_left _ _),
        map_cycle hI (E := T ∘ d.first) (fun r _ => hτ₁ r)
          (fun r hr => hT₁ r (fun e => hJI j List.mem_cons_self (e ▸ .tail _ hr))
            (ne_of_mem_of_not_mem hr hiI))
          (X := d.first j) (Equiv.swap_apply_right _ _)]
      simp [List.rotate_cons_succ]
    · rw [map_cycle hJ (E := T ∘ d.second) (fun r hr => hτ₂ r ((hdJ r).2 hr))
        (fun r hr => hT₂ r ((hdJ r).2 (.tail _ hr))) (X := d.second j) (hT₂ j hdj)]
      simp [List.rotate_cons_succ]
  induction F using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, smul_mul_assoc]
    congr 1
    obtain ⟨s, hs'⟩ := exists_sum_tmul R
    let A := listWord (i :: I) f
    let Θ : H ⊗[k] H →ₗ[k] k := listsValue μ C f • ∑ e ∈ s,
      (TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map (μ ∘ₗ LinearMap.mulRight k (e.2 * A)) (μ ∘ₗ LinearMap.mulRight k e.1)
    have key := d.map_double_tprod hnJ hdJ f
      (cycleTrace μ τ ∘ₗ LinearMap.mulRight k (legs k (d.second j) (d.first j) R)) Θ fun g hg => ?_
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at key
      rw [key]
      simp only [Θ, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, smul_eq_mul, hv.sum_slide_right hs' hr]
      rw [Finset.mul_sum, hs', map_sum, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => by
        rw [cycleTrace_tprod_crossing hμ hC, mul_comm, mul_assoc A, ← hμ A]
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Θ, LinearMap.smul_apply,
        LinearMap.sum_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        smul_eq_mul]
      rw [hs', map_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [legs_tmul, single_eq_tprod, single_eq_tprod, PiTensorProduct.tprod_mul_tprod,
        PiTensorProduct.tprod_mul_tprod, d.cycleTrace_tprod_doubled hμ hcyc g _ fun l hl p hp => by
          simp [d.first_ne_second p j hdj,
            d.first_injective.ne (show p ≠ j from fun h =>
              (hrest l hl p hp).1 (h ▸ List.mem_cons_self))],
        listWord_append]
      simp only [List.map_cons]
      rw [listWord_congr (l := d.first i :: I.map d.first) (g := g) fun r hr => by
          rw [← List.map_cons] at hr
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [d.first_ne_second p j hdj,
            d.first_injective.ne (show p ≠ j from fun h => hJI j List.mem_cons_self (h ▸ hp))],
        listWord_cons_mul g _ fun r hr => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [d.first_ne_second p j hdj, d.first_injective.ne (ne_of_mem_of_not_mem hp hjJ)],
        listWord_cons_mul g _ fun r hr => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          simp [(d.first_ne_second j p ((hdJ p).2 (.tail _ hp))).symm,
            show d.second p ≠ d.second j from fun h => ne_of_mem_of_not_mem hp hjJ
              (d.second_injOn ((hdJ p).2 (.tail _ hp)) hdj h)],
        ← List.map_cons, ← List.map_cons, ← List.map_cons, listWord_map, listWord_map,
        listWord_map, listWord_congr (l := i :: I) (f := g ∘ d.first) (g := f)
          fun p hp => hg p fun hp' => hJI p hp' hp,
        listsValue_congr (f := g ∘ d.first) (g := f) fun p hp => hg p fun hp' => by
          obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
          exact (hrest l hl p hp).1 hp']
      simp [A, d.first_ne_second j j hdj, (d.first_ne_second j j hdj).symm, mul_comm]
      rw [hμ A, mul_assoc]

end Doubling

end Canon.BraidBeads

end
