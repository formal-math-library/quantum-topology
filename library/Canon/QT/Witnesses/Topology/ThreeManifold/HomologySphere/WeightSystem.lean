import Canon.Topology.ThreeManifold.HomologySphere.WeightSystem
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing

noncomputable section

namespace QT.Witnesses.Topology.ThreeManifold.HomologySphere.WeightSystem

open JacobiDiagram

/-- Vacuum diagrams. -/
abbrev VD : Type := JacobiDiagram (.twist 0) Empty

/-- Half-edges of vacuum diagrams. -/
abbrev VE : Type := HalfEdge (.twist 0) Empty

/-- The vertex of a half-edge (`0` off the trivalent vertices, which do not occur). -/
def vert : VE → ℕ
  | .inner v _ => v
  | _ => 0

/-- The slot of a half-edge. -/
def slot : VE → Fin 3
  | .inner _ k => k
  | _ => 0

/-- The index `3 v + k` of the slot `k` at `v`. -/
def idx (e : VE) : ℕ := 3 * vert e + slot e

/-- Every vacuum half-edge is a slot of a trivalent vertex. -/
theorem eq_inner (e : VE) : e = .inner (vert e) (slot e) := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · rfl
  · exact y.elim
  · rcases j with i | i <;> exact absurd i.2 (by simp [TangleSkeleton.twist])

theorem idx_injective : Function.Injective idx := by
  intro e e' h
  rw [eq_inner e, eq_inner e']
  unfold idx at h
  have h1 := (slot e).2
  have h2 := (slot e').2
  have hv : vert e = vert e' := by omega
  have hs : slot e = slot e' := Fin.ext (by omega)
  rw [hv, hs]

theorem pair_mem {D : VD} {e : VE} (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he

theorem pair_ne {D : VD} {e : VE} (he : e ∈ D.ends) : D.pair e ≠ e :=
  fun h => (D.pair_eq_self e).1 h he

theorem mem_iff_of_isRelabel {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') (e : VE) :
    σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Inhabited ι] [CommRing R]

open Classical in
/-- A colouring of the half-edges of `D`, extended by `default`. -/
def ext (D : VD) (c : D.ends → ι) : VE → ι := fun e =>
  if h : e ∈ D.ends then c ⟨e, h⟩ else default

theorem ext_of_mem {D : VD} (c : D.ends → ι) {e : VE} (h : e ∈ D.ends) : ext D c e = c ⟨e, h⟩ :=
  dif_pos h

theorem ext_of_not_mem {D : VD} (c : D.ends → ι) {e : VE} (h : e ∉ D.ends) :
    ext D c e = default :=
  dif_neg h

/-- The vertex factor at `v`. -/
def vfac (f : ι → ι → ι → R) (κ : VE → ι) (v : ℕ) : R :=
  f (κ (.inner v 0)) (κ (.inner v 1)) (κ (.inner v 2))

/-- The edge factor at `e` (each edge counted from its half-edge of smaller index). -/
def efac (Ω : ι → ι → R) (D : VD) (κ : VE → ι) (e : VE) : R :=
  if idx e < idx (D.pair e) then Ω (κ e) (κ (D.pair e)) else 1

/-- The trivalent vertices of `D`. -/
def verts (D : VD) : Finset ℕ := (D.ends.filter (slot · = 0)).image vert

theorem mem_verts {D : VD} {v : ℕ} : v ∈ verts D ↔ .inner v 0 ∈ D.ends := by
  unfold verts
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hs⟩, rfl⟩
    rw [eq_inner e, hs] at he
    exact he
  · intro h
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem prod_vfac (f : ι → ι → ι → R) (κ : VE → ι) (D : VD) :
    ∏ e ∈ D.ends, (if slot e = 0 then vfac f κ (vert e) else 1) =
      ∏ v ∈ verts D, vfac f κ v := by
  rw [← Finset.prod_filter, verts, Finset.prod_image]
  intro e he e' he' h
  simp only [Finset.coe_filter] at he he'
  rw [eq_inner e, eq_inner e', he.2, he'.2]
  exact congrArg (HalfEdge.inner · 0) h

/-- The summand of the weight at the colouring `κ`. -/
def integrand (f : ι → ι → ι → R) (Ω : ι → ι → R) (D : VD) (κ : VE → ι) : R :=
  (∏ v ∈ verts D, vfac f κ v) * ∏ e ∈ D.ends, efac Ω D κ e

theorem tensorWeight_eq (f : ι → ι → ι → R) (Ω : ι → ι → R) (D : VD) :
    tensorWeight f Ω D = ∑ c : D.ends → ι, integrand f Ω D (ext D c) := by
  unfold tensorWeight integrand
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← prod_vfac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have hp := pair_mem he
  obtain ⟨v, k, rfl⟩ : ∃ v k, e = .inner v k := ⟨_, _, eq_inner e⟩
  have hm : ∀ k', HalfEdge.inner v k' ∈ D.ends := fun k' => D.inner_mem _ _ k' he
  dsimp only
  congr 1
  · simp only [slot, vert]
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true, dif_pos (hm 0), dif_pos (hm 1), dif_pos (hm 2), vfac,
        ext_of_mem c (hm 0), ext_of_mem c (hm 1), ext_of_mem c (hm 2)]
    · simp only [h0, if_false]
  · unfold efac
    obtain ⟨w, l, hw⟩ : ∃ w l, D.pair (.inner v k) = .inner w l := ⟨_, _, eq_inner _⟩
    rw [hw] at hp ⊢
    simp only [idx, vert, slot]
    by_cases h0 : 3 * v + (k : ℕ) < 3 * w + (l : ℕ)
    · simp only [h0, if_true, dif_pos he, dif_pos hp, ext_of_mem c he, ext_of_mem c hp]
    · simp only [h0, if_false]

/-- A product over the edges of a fixed-point-free involution does not depend on which half of
each edge is chosen, when the factor is symmetric. -/
theorem prod_orient {α : Type*} [DecidableEq α] (S : Finset α) (p : α → α)
    (hp : ∀ e ∈ S, p e ∈ S) (hpp : ∀ e, p (p e) = e) (g : α → R) (hg : ∀ e, g (p e) = g e)
    (A A' : α → Prop) [DecidablePred A] [DecidablePred A']
    (hA : ∀ e ∈ S, (A (p e) ↔ ¬ A e)) (hA' : ∀ e ∈ S, (A' (p e) ↔ ¬ A' e)) :
    ∏ e ∈ S, (if A e then g e else 1) = ∏ e ∈ S, (if A' e then g e else 1) := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  refine Finset.prod_nbij' (fun e => if A' e then e else p e) (fun e => if A e then e else p e)
    ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    split_ifs with h
    · exact ⟨he.1, h⟩
    · exact ⟨hp e he.1, (hA' e he.1).2 h⟩
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    split_ifs with h
    · exact ⟨he.1, h⟩
    · exact ⟨hp e he.1, (hA e he.1).2 h⟩
  · intro e he
    simp only [Finset.mem_filter] at he
    by_cases h : A' e
    · simp only [h, if_true, he.2]
    · have : ¬ A (p e) := fun h' => (hA e he.1).1 h' he.2
      simp only [h, if_false, this, hpp]
  · intro e he
    simp only [Finset.mem_filter] at he
    by_cases h : A e
    · simp only [h, if_true, he.2]
    · have : ¬ A' (p e) := fun h' => (hA' e he.1).1 h' he.2
      simp only [h, if_false, this, hpp]
  · intro e he
    by_cases h : A' e
    · simp only [h, if_true]
    · simp only [h, if_false, hg]

/-- The colourings of `D` and of a renamed `D'` correspond. -/
def relabelEquiv {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') :
    (D.ends → ι) ≃ (D'.ends → ι) :=
  Equiv.arrowCongr (σ.subtypeEquiv fun e => (mem_iff_of_isRelabel h e).symm) (Equiv.refl ι)

theorem ext_relabelEquiv {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D')
    (c : D.ends → ι) : ext D' (relabelEquiv h c) = ext D c ∘ σ.symm := by
  funext e
  have hm := mem_iff_of_isRelabel h (σ.symm e)
  rw [Equiv.apply_symm_apply] at hm
  by_cases he : e ∈ D'.ends
  · rw [ext_of_mem _ he, Function.comp_apply, ext_of_mem _ (hm.1 he)]
    rfl
  · rw [ext_of_not_mem _ he, Function.comp_apply, ext_of_not_mem _ (fun h' => he (hm.2 h'))]

theorem ends_eq_map {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') :
    D'.ends = D.ends.map σ.toEmbedding := by
  ext e
  rw [Finset.mem_map_equiv, ← mem_iff_of_isRelabel h, Equiv.apply_symm_apply]

theorem ends_eq_of_isRelabel {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D')
    (hσ : ∀ e, σ e ≠ e → e ∈ D.ends) : D'.ends = D.ends := by
  ext e
  have hm := mem_iff_of_isRelabel h (σ.symm e)
  rw [Equiv.apply_symm_apply] at hm
  rw [hm]
  by_cases he : σ.symm e = e
  · rw [he]
  · have h1 : σ.symm e ∈ D.ends := hσ _ (by rw [Equiv.apply_symm_apply]; exact Ne.symm he)
    have h2 : e ∈ D.ends := hσ _ fun h' => he (by
      rw [Equiv.symm_apply_eq]; exact h'.symm)
    exact ⟨fun _ => h2, fun _ => h1⟩

theorem verts_eq_of_ends_eq {D D' : VD} (h : D'.ends = D.ends) : verts D' = verts D := by
  ext v
  rw [mem_verts, mem_verts, h]

/-- The weight of a renamed diagram, as a sum over the colourings of the original one. -/
theorem tensorWeight_relabel (f : ι → ι → ι → R) (Ω : ι → ι → R) (hΩ : ∀ i j, Ω i j = Ω j i)
    {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') :
    tensorWeight f Ω D' = ∑ c : D.ends → ι,
      (∏ v ∈ verts D', vfac f (ext D c ∘ σ.symm) v) * ∏ e ∈ D.ends, efac Ω D (ext D c) e := by
  rw [tensorWeight_eq, ← (relabelEquiv h).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integrand, ext_relabelEquiv]
  congr 1
  have h' : ∀ e, D'.pair (σ e) = σ (D.pair e) := h
  rw [ends_eq_map h, Finset.prod_map]
  simp only [Equiv.toEmbedding_apply, efac, h', Function.comp_apply, Equiv.symm_apply_apply]
  have hne : ∀ e ∈ D.ends, ∀ τ : Equiv.Perm VE, idx (τ (D.pair e)) ≠ idx (τ e) :=
    fun e he τ hi => pair_ne he (τ.injective (idx_injective hi))
  refine prod_orient _ _ (fun e he => pair_mem he) D.pair_pair _
    (fun e => by rw [D.pair_pair, hΩ]) _ _ (fun e he => ?_) (fun e he => ?_)
  · rw [D.pair_pair]
    have := hne e he σ
    omega
  · rw [D.pair_pair]
    have := hne e he 1
    simp only [Equiv.Perm.one_apply] at this
    omega

/-- Renaming by a permutation that renumbers and rotates the trivalent vertices preserves the
weight, for a cyclically symmetric vertex tensor. -/
theorem prod_vfac_iso (f : ι → ι → ι → R) (hf : ∀ a b d, f b d a = f a b d)
    {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') (τ : ℕ → ℕ) (ρ : ℕ → Fin 3)
    (hτ : ∀ v k, σ (.inner v k) = .inner (τ v) (k + ρ v)) (κ : VE → ι) :
    ∏ w ∈ verts D', vfac f (κ ∘ σ.symm) w = ∏ v ∈ verts D, vfac f κ v := by
  have hinj : Function.Injective τ := by
    intro v v' hv
    have h1 := hτ v 0
    rw [zero_add] at h1
    have h2 := hτ v' (ρ v - ρ v')
    rw [sub_add_cancel, ← hv, ← h1] at h2
    exact (HalfEdge.inner.inj (σ.injective h2)).1.symm
  have himg : verts D' = (verts D).image τ := by
    ext w
    rw [mem_verts, Finset.mem_image]
    constructor
    · intro hw
      have hm := (mem_iff_of_isRelabel h (σ.symm (.inner w 0))).1 (by
        rw [Equiv.apply_symm_apply]; exact hw)
      set e := σ.symm (.inner w 0) with he
      have hσe : σ e = .inner w 0 := by rw [he, Equiv.apply_symm_apply]
      rw [eq_inner e, hτ] at hσe
      refine ⟨vert e, mem_verts.2 ?_, (HalfEdge.inner.inj hσe).1⟩
      rw [eq_inner e] at hm
      exact D.inner_mem _ _ _ hm
    · rintro ⟨v, hv, rfl⟩
      have := (mem_iff_of_isRelabel h (.inner v 0)).2 (mem_verts.1 hv)
      rw [hτ] at this
      exact D'.inner_mem _ _ _ this
  rw [himg, Finset.prod_image fun v _ v' _ hv => hinj hv]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hs : ∀ j, σ.symm (.inner (τ v) j) = .inner v (j - ρ v) := fun j => by
    rw [Equiv.symm_apply_eq, hτ, sub_add_cancel]
  simp only [vfac, Function.comp_apply, hs]
  generalize ρ v = r
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  · rfl
  · rw [show (0 : Fin 3) - 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
      show (2 : Fin 3) - 1 = 1 from rfl, hf, hf]
  · rw [show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
      show (2 : Fin 3) - 2 = 0 from rfl, hf]

/-- The renaming relator: isomorphic diagrams have the same weight. -/
theorem tensorWeight_iso (f : ι → ι → ι → R) (Ω : ι → ι → R) (hf : ∀ a b d, f b d a = f a b d)
    (hΩ : ∀ i j, Ω i j = Ω j i) {D D' : VD} (h : IsIso D D') :
    tensorWeight f Ω D' = tensorWeight f Ω D := by
  obtain ⟨σ, hσ, hv, -⟩ := h
  choose τ ρ hτ using hv
  rw [tensorWeight_relabel f Ω hΩ hσ, tensorWeight_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prod_vfac_iso f hf hσ τ ρ (fun v k => by rw [hτ, add_comm]), integrand]

theorem swap_congr (i₁ i₂ : DecidableEq VE) (a b : VE) :
    @Equiv.swap VE i₁ a b = @Equiv.swap VE i₂ a b := by
  congr
  exact Subsingleton.elim _ _

/-- The AS relator: reversing the cyclic order at one vertex negates the weight, for a vertex
tensor antisymmetric in its last two slots. -/
theorem tensorWeight_as (f : ι → ι → ι → R) (Ω : ι → ι → R) (hf : ∀ a b d, f a d b = - f a b d)
    (hΩ : ∀ i j, Ω i j = Ω j i) {D D' : VD} (h : IsAS D D') :
    tensorWeight f Ω D' = - tensorWeight f Ω D := by
  obtain ⟨v, hv, hσ⟩ := h
  rw [swap_congr _ inferInstance] at hσ
  have hends : D'.ends = D.ends := ends_eq_of_isRelabel hσ fun e he => by
    rcases (Equiv.swap_apply_ne_self_iff.1 he).2 with rfl | rfl <;> exact D.inner_mem _ _ _ hv
  rw [tensorWeight_relabel f Ω hΩ hσ, tensorWeight_eq, ← Finset.sum_neg_distrib,
    verts_eq_of_ends_eq hends]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hvm := mem_verts.2 hv
  rw [integrand, ← Finset.mul_prod_erase _ _ hvm, ← Finset.mul_prod_erase _ _ hvm,
    Equiv.symm_swap]
  have h1 : vfac f (ext D c ∘ Equiv.swap (.inner v 1) (.inner v 2)) v = - vfac f (ext D c) v := by
    simp only [vfac, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hf]
  have h2 : ∀ w ∈ (verts D).erase v,
      vfac f (ext D c ∘ Equiv.swap (.inner v 1) (.inner v 2)) w = vfac f (ext D c) w := by
    intro w hw
    have hwv := Finset.ne_of_mem_erase hw
    simp only [vfac, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hwv]) (by simp [hwv]),
      Equiv.swap_apply_of_ne_of_ne (by simp [hwv]) (by simp [hwv]),
      Equiv.swap_apply_of_ne_of_ne (by simp [hwv]) (by simp [hwv])]
  rw [h1, Finset.prod_congr rfl h2]
  ring

theorem ext_update {D : VD} (c : D.ends → ι) (a : D.ends) (p : ι) :
    ext D (Function.update c a p) = Function.update (ext D c) a.1 p := by
  funext e
  by_cases he : e ∈ D.ends
  · rw [ext_of_mem _ he]
    by_cases hea : e = a.1
    · subst hea
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hea (congrArg Subtype.val h)),
        Function.update_of_ne hea, ext_of_mem _ he]
  · have : e ≠ a.1 := fun h => he (h ▸ a.2)
    rw [ext_of_not_mem _ he, Function.update_of_ne this, ext_of_not_mem _ he]

theorem sum_update_eq (S : Type*) [Fintype S] [DecidableEq S] (a : S) (G : (S → ι) → R) :
    ∑ c, ∑ p, G (Function.update c a p) = Fintype.card ι • ∑ c, G c := by
  rw [← Fintype.sum_prod_type' (f := fun c p => G (Function.update c a p))]
  let e : (S → ι) × ι ≃ (S → ι) × ι :=
    { toFun := fun x => (Function.update x.1 a x.2, x.1 a)
      invFun := fun x => (Function.update x.1 a x.2, x.1 a)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  rw [Fintype.sum_equiv e (fun x => G (Function.update x.1 a x.2)) (fun x => G x.1)
    (fun x => rfl), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]

theorem sum_eq_zero_of_update {K : Type*} [Field K] [CharZero K] [Nonempty ι] {S : Type*}
    [Fintype S] [DecidableEq S] (a b : S) (G : (S → ι) → K)
    (h : ∀ c, ∑ p, ∑ q, G (Function.update (Function.update c a p) b q) = 0) :
    ∑ c, G c = 0 := by
  have hc : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ c, ∑ q, G (Function.update c b q) = 0 := by
    have := sum_update_eq S a (fun c => ∑ q, G (Function.update c b q))
    simp only [h, Finset.sum_const_zero, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc
  have := sum_update_eq S b G
  rw [h1, nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hc

/-- The IHX relator: the three weights sum to `0`, when the vertex tensor contracted along an
edge satisfies the Jacobi identity. -/
theorem tensorWeight_ihx {K : Type*} [Field K] [CharZero K] (f : ι → ι → ι → K)
    (Ω : ι → ι → K) (hΩ : ∀ i j, Ω i j = Ω j i)
    (hJ : ∀ x y z t, ∑ p, ∑ q,
      Ω p q * (f p x y * f q z t + f p z x * f q y t + f p y z * f q x t) = 0)
    {D₁ D₂ D₃ : VD} (h : IsIHX D₁ D₂ D₃) :
    tensorWeight f Ω D₁ + tensorWeight f Ω D₂ + tensorWeight f Ω D₃ = 0 := by
  obtain ⟨u, w, huw, h1, hσ₂, hσ₃⟩ := h
  rw [swap_congr _ inferInstance (.inner u 1), swap_congr _ inferInstance (.inner u 2)]
    at hσ₂ hσ₃
  set σ : Equiv.Perm VE :=
    Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1) with hσ
  have hσ₃' : IsRelabel (σ * σ) D₁ D₃ := fun e =>
    (hσ₃ (σ e)).trans (congrArg σ (hσ₂ e))
  have hσ₁ : IsRelabel 1 D₁ D₁ := fun e => rfl
  have hu0 : HalfEdge.inner u 0 ∈ D₁.ends := by
    by_contra hn
    have := (D₁.pair_eq_self _).2 hn
    rw [h1] at this
    exact huw (HalfEdge.inner.inj this).1.symm
  have hw0 : HalfEdge.inner w 0 ∈ D₁.ends := h1 ▸ pair_mem hu0
  have hum : ∀ k, HalfEdge.inner u k ∈ D₁.ends := fun k => D₁.inner_mem _ _ _ hu0
  have hwm : ∀ k, HalfEdge.inner w k ∈ D₁.ends := fun k => D₁.inner_mem _ _ _ hw0
  have hwu := Ne.symm huw
  have hσu1 : σ (.inner u 1) = .inner u 2 := by
    simp [hσ, Equiv.swap_apply_def, huw, hwu]
  have hσu2 : σ (.inner u 2) = .inner w 1 := by
    simp [hσ, Equiv.swap_apply_def, huw, hwu]
  have hσw1 : σ (.inner w 1) = .inner u 1 := by
    simp [hσ, Equiv.swap_apply_def, huw, hwu]
  have hfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → σ e = e := by
    intro e h1 h2 h3
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hmoved : ∀ e, σ e ≠ e → e ∈ D₁.ends := by
    intro e he
    by_cases h1 : e = .inner u 1
    · exact h1 ▸ hum 1
    by_cases h2 : e = .inner u 2
    · exact h2 ▸ hum 2
    by_cases h3 : e = .inner w 1
    · exact h3 ▸ hwm 1
    exact absurd (hfix e h1 h2 h3) he
  have hends₂ : D₂.ends = D₁.ends := ends_eq_of_isRelabel hσ₂ hmoved
  have hends₃ : D₃.ends = D₁.ends :=
    (ends_eq_of_isRelabel hσ₃ fun e he => hends₂ ▸ hmoved e he).trans hends₂
  have hs1 : ∀ e, σ.symm e = e ↔ σ e = e := fun e => by
    rw [Equiv.symm_apply_eq, eq_comm]
  have hs2 : ∀ e, (σ * σ).symm e = e ↔ (σ * σ) e = e := fun e => by
    rw [Equiv.symm_apply_eq, eq_comm]
  rw [tensorWeight_relabel f Ω hΩ hσ₁, tensorWeight_relabel f Ω hΩ hσ₂,
    tensorWeight_relabel f Ω hΩ hσ₃', verts_eq_of_ends_eq hends₂,
    verts_eq_of_ends_eq hends₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← add_mul]
  refine sum_eq_zero_of_update ⟨_, hu0⟩ ⟨_, hw0⟩ _ fun c => ?_
  simp only [ext_update]
  set κ := ext D₁ c
  have hne : ∀ (v k v' k'), (v ≠ v' ∨ k ≠ k') →
      (HalfEdge.inner v k : VE) ≠ HalfEdge.inner v' k' := by
    intro v k v' k' h he
    obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj he
    simp at h
  have hE : ∀ p q, ∏ e ∈ D₁.ends, efac Ω D₁
      (Function.update (Function.update κ (.inner u 0) p) (.inner w 0) q) e =
      Ω p q * ∏ e ∈ (D₁.ends.erase (.inner u 0)).erase (.inner w 0), efac Ω D₁ κ e := by
    intro p q
    have hw0' : HalfEdge.inner w 0 ∈ D₁.ends.erase (.inner u 0) :=
      Finset.mem_erase.2 ⟨hne _ _ _ _ (Or.inl hwu), hw0⟩
    rw [← Finset.mul_prod_erase _ _ hu0, ← Finset.mul_prod_erase _ _ hw0', ← mul_assoc]
    congr 1
    · have hp1 : D₁.pair (.inner w 0) = .inner u 0 := by rw [← h1, D₁.pair_pair]
      have hi : idx (.inner u 0) ≠ idx (.inner w 0) := fun h =>
        hne _ _ _ _ (Or.inl huw) (idx_injective h)
      simp only [efac, h1, hp1, Function.update_self,
        Function.update_of_ne (hne _ _ _ _ (Or.inl huw))]
      by_cases hlt : idx (.inner u 0) < idx (.inner w 0)
      · rw [if_pos hlt, if_neg (by omega), mul_one]
      · rw [if_neg hlt, if_pos (by omega), one_mul, hΩ]
    · refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨hew, heu, -⟩ : e ≠ .inner w 0 ∧ e ≠ .inner u 0 ∧ True := by
        simp only [Finset.mem_erase] at he
        exact ⟨he.1, he.2.1, trivial⟩
      have hpu : D₁.pair e ≠ .inner u 0 := fun h' => hew (by rw [← h1, ← h', D₁.pair_pair])
      have hpw : D₁.pair e ≠ .inner w 0 := fun h' => heu (by
        rw [← D₁.pair_pair e, h', ← h1, D₁.pair_pair])
      simp only [efac, Function.update_of_ne hew, Function.update_of_ne heu,
        Function.update_of_ne hpu, Function.update_of_ne hpw]
  have hV : ∀ (τ : Equiv.Perm VE), (∀ v k, v ≠ u → v ≠ w → τ (.inner v k) = .inner v k) →
      ∀ p q, ∏ v ∈ verts D₁, vfac f
        (Function.update (Function.update κ (.inner u 0) p) (.inner w 0) q ∘ τ) v =
      vfac f (Function.update (Function.update κ (.inner u 0) p) (.inner w 0) q ∘ τ) u *
        vfac f (Function.update (Function.update κ (.inner u 0) p) (.inner w 0) q ∘ τ) w *
        ∏ v ∈ ((verts D₁).erase u).erase w, vfac f κ v := by
    intro τ hτ p q
    have hu' : u ∈ verts D₁ := mem_verts.2 hu0
    have hw' : w ∈ (verts D₁).erase u := Finset.mem_erase.2 ⟨hwu, mem_verts.2 hw0⟩
    rw [← Finset.mul_prod_erase _ _ hu', ← Finset.mul_prod_erase _ _ hw', ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [Finset.mem_erase] at hv
    have h1 : ∀ k, (HalfEdge.inner v k : VE) ≠ .inner u 0 := fun k =>
      hne _ _ _ _ (Or.inl hv.2.1)
    have h2 : ∀ k, (HalfEdge.inner v k : VE) ≠ .inner w 0 := fun k =>
      hne _ _ _ _ (Or.inl hv.1)
    simp only [vfac, Function.comp_apply, hτ v _ hv.2.1 hv.1, Function.update_of_ne (h1 _),
      Function.update_of_ne (h2 _)]
  have hτ₁ : ∀ v k, v ≠ u → v ≠ w → (1 : Equiv.Perm VE).symm (.inner v k) = .inner v k :=
    fun _ _ _ _ => rfl
  have hfix' : ∀ v k, v ≠ u → v ≠ w → σ (.inner v k) = .inner v k := fun v k hu hw =>
    hfix _ (hne _ _ _ _ (Or.inl hu)) (hne _ _ _ _ (Or.inl hu)) (hne _ _ _ _ (Or.inl hw))
  have hτ₂ : ∀ v k, v ≠ u → v ≠ w → σ.symm (.inner v k) = .inner v k := fun v k hu hw =>
    (hs1 _).2 (hfix' v k hu hw)
  have hτ₃ : ∀ v k, v ≠ u → v ≠ w → (σ * σ).symm (.inner v k) = .inner v k :=
    fun v k hu hw => (hs2 _).2 (by rw [Equiv.Perm.mul_apply, hfix' v k hu hw, hfix' v k hu hw])
  simp only [hV _ hτ₁, hV _ hτ₂, hV _ hτ₃, hE]
  have i20 : σ.symm (.inner u 0) = .inner u 0 := (hs1 _).2 (hfix _ (hne _ _ _ _ (by simp))
    (hne _ _ _ _ (by simp)) (hne _ _ _ _ (Or.inl huw)))
  have i21 : σ.symm (.inner u 1) = .inner w 1 := by rw [Equiv.symm_apply_eq, hσw1]
  have i22 : σ.symm (.inner u 2) = .inner u 1 := by rw [Equiv.symm_apply_eq, hσu1]
  have j20 : σ.symm (.inner w 0) = .inner w 0 := (hs1 _).2 (hfix _ (hne _ _ _ _ (Or.inl hwu))
    (hne _ _ _ _ (Or.inl hwu)) (hne _ _ _ _ (by simp)))
  have j21 : σ.symm (.inner w 1) = .inner u 2 := by rw [Equiv.symm_apply_eq, hσu2]
  have j22 : σ.symm (.inner w 2) = .inner w 2 := (hs1 _).2 (hfix _ (hne _ _ _ _ (Or.inl hwu))
    (hne _ _ _ _ (Or.inl hwu)) (hne _ _ _ _ (by simp)))
  have hsq : ∀ e, (σ * σ).symm e = σ.symm (σ.symm e) := fun e => by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  simp only [vfac, Function.comp_apply, hsq, i20, i21, i22, j20, j21, j22,
    Equiv.Perm.one_symm, Equiv.Perm.one_apply]
  have hu0w0 : (HalfEdge.inner u 0 : VE) ≠ .inner w 0 := hne _ _ _ _ (Or.inl huw)
  have hn : ∀ v k, k ≠ 0 → (HalfEdge.inner v k : VE) ≠ .inner u 0 ∧
      (HalfEdge.inner v k : VE) ≠ .inner w 0 := fun v k hk =>
    ⟨hne _ _ _ _ (Or.inr hk), hne _ _ _ _ (Or.inr hk)⟩
  simp only [Function.update_self, Function.update_of_ne hu0w0,
    Function.update_of_ne (hn _ 1 (by decide)).1, Function.update_of_ne (hn _ 1 (by decide)).2,
    Function.update_of_ne (hn _ 2 (by decide)).1, Function.update_of_ne (hn _ 2 (by decide)).2]
  have key := hJ (κ (.inner u 1)) (κ (.inner u 2)) (κ (.inner w 1)) (κ (.inner w 2))
  calc _ = (∏ v ∈ ((verts D₁).erase u).erase w, vfac f κ v) *
        (∏ e ∈ (D₁.ends.erase (.inner u 0)).erase (.inner w 0), efac Ω D₁ κ e) *
        ∑ p, ∑ q, Ω p q * (f p (κ (.inner u 1)) (κ (.inner u 2)) *
          f q (κ (.inner w 1)) (κ (.inner w 2)) +
          f p (κ (.inner w 1)) (κ (.inner u 1)) * f q (κ (.inner u 2)) (κ (.inner w 2)) +
          f p (κ (.inner u 2)) (κ (.inner w 1)) * f q (κ (.inner u 1)) (κ (.inner w 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [vfac]
        ring
    _ = 0 := by rw [key, mul_zero]

/-- The weight is multiplicative under disjoint union. -/
theorem tensorWeight_union (f : ι → ι → ι → R) (Ω : ι → ι → R) {D E F : VD}
    (h : IsDisjUnion D E F) : tensorWeight f Ω F = tensorWeight f Ω D * tensorWeight f Ω E := by
  obtain ⟨hdisj, hF, hpD, hpE⟩ := h
  have hDE : ∀ e, e ∈ D.ends → e ∉ E.ends := fun e h1 h2 => Finset.disjoint_left.1 hdisj h1 h2
  let gl : (D.ends → ι) × (E.ends → ι) ≃ (F.ends → ι) :=
    { toFun := fun x e => if h : e.1 ∈ D.ends then x.1 ⟨e.1, h⟩ else
        x.2 ⟨e.1, ((hF e.1).1 e.2).resolve_left h⟩
      invFun := fun c => (fun e => c ⟨e.1, (hF _).2 (Or.inl e.2)⟩,
        fun e => c ⟨e.1, (hF _).2 (Or.inr e.2)⟩)
      left_inv := fun x => by
        ext e
        · exact dif_pos e.2
        · exact dif_neg (hDE _ · e.2)
      right_inv := fun c => by
        funext e
        dsimp only
        split_ifs <;> rfl }
  have aD : ∀ x : (D.ends → ι) × (E.ends → ι), ∀ e ∈ D.ends, ext F (gl x) e = ext D x.1 e :=
    fun x e he => by
      rw [ext_of_mem _ ((hF e).2 (Or.inl he)), ext_of_mem _ he]
      exact dif_pos he
  have aE : ∀ x : (D.ends → ι) × (E.ends → ι), ∀ e ∈ E.ends, ext F (gl x) e = ext E x.2 e :=
    fun x e he => by
      rw [ext_of_mem _ ((hF e).2 (Or.inr he)), ext_of_mem _ he]
      exact dif_neg fun h' => hDE e h' he
  have hFe : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [hF, Finset.mem_union]
  have hVe : verts F = verts D ∪ verts E := by
    ext v
    rw [Finset.mem_union, mem_verts, mem_verts, mem_verts, hF]
  have hVd : Disjoint (verts D) (verts E) := Finset.disjoint_left.2 fun v h1 h2 =>
    hDE _ (mem_verts.1 h1) (mem_verts.1 h2)
  rw [tensorWeight_eq, tensorWeight_eq, tensorWeight_eq, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type' (f := fun a b => integrand f Ω D (ext D a) *
      integrand f Ω E (ext E b)), ← gl.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have vD : ∀ v ∈ verts D, vfac f (ext F (gl x)) v = vfac f (ext D x.1) v := fun v hv => by
    have := mem_verts.1 hv
    simp only [vfac, aD x _ (D.inner_mem _ _ _ this)]
  have vE : ∀ v ∈ verts E, vfac f (ext F (gl x)) v = vfac f (ext E x.2) v := fun v hv => by
    have := mem_verts.1 hv
    simp only [vfac, aE x _ (E.inner_mem _ _ _ this)]
  have eD : ∀ e ∈ D.ends, efac Ω F (ext F (gl x)) e = efac Ω D (ext D x.1) e := fun e he => by
    simp only [efac, hpD e he, aD x _ he, aD x _ (pair_mem he)]
  have eE : ∀ e ∈ E.ends, efac Ω F (ext F (gl x)) e = efac Ω E (ext E x.2) e := fun e he => by
    simp only [efac, hpE e he, aE x _ he, aE x _ (pair_mem he)]
  rw [integrand, integrand, integrand, hVe, Finset.prod_union hVd,
    Finset.prod_congr hFe fun _ _ => rfl, Finset.prod_union hdisj, Finset.prod_congr rfl vD,
    Finset.prod_congr rfl vE,
    Finset.prod_congr rfl eD, Finset.prod_congr rfl eE]
  ring

theorem tensorWeight_of_ends_eq_empty (f : ι → ι → ι → R) (Ω : ι → ι → R) {D : VD}
    (hD : D.ends = ∅) : tensorWeight f Ω D = 1 := by
  have : IsEmpty D.ends := ⟨fun e => by simpa [hD] using e.2⟩
  have hv : verts D = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
    have := mem_verts.1 hv
    rw [hD] at this
    exact Finset.notMem_empty _ this
  rw [tensorWeight_eq, Fintype.sum_unique, integrand, hv, Finset.prod_empty, one_mul]
  exact Finset.prod_eq_one fun e he => absurd he (by rw [hD]; exact Finset.notMem_empty e)

theorem degree_eq (D : VD) : D.degree = D.ends.card / 3 / 2 := by
  unfold JacobiDiagram.degree
  have h1 : D.ends.filter (·.isInner) = D.ends := Finset.filter_true_of_mem fun e _ => by
    rw [eq_inner e]
    rfl
  have h2 : D.ends.filter (!·.isInner) = ∅ := Finset.filter_false_of_mem fun e _ => by
    rw [eq_inner e]
    simp [HalfEdge.isInner]
  rw [h1, h2, Finset.card_empty, add_zero]

theorem card_ends (D : VD) : D.ends.card = 3 * (verts D).card := by
  have : D.ends = ((verts D) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun x => (HalfEdge.inner x.1 x.2 : VE)) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists,
      mem_verts]
    constructor
    · intro he
      refine ⟨vert e, slot e, ?_, (eq_inner e).symm⟩
      rw [eq_inner e] at he
      exact D.inner_mem _ _ _ he
    · rintro ⟨v, k, hv, rfl⟩
      exact D.inner_mem _ _ _ hv
  rw [this, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, mul_comm]
  rintro ⟨v, k⟩ ⟨v', k'⟩ h
  obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
  rfl

theorem two_dvd_card (D : VD) : 2 ∣ D.ends.card := by
  have h : (D.ends.filter (fun e => idx e < idx (D.pair e))).card +
      (D.ends.filter (fun e => ¬ idx e < idx (D.pair e))).card = D.ends.card :=
    Finset.card_filter_add_card_filter_not _
  have hne : ∀ e ∈ D.ends, idx (D.pair e) ≠ idx e := fun e he h' =>
    pair_ne he (idx_injective h')
  have h2 : (D.ends.filter (fun e => ¬ idx e < idx (D.pair e))).card =
      (D.ends.filter (fun e => idx e < idx (D.pair e))).card := by
    apply Finset.card_nbij' D.pair D.pair
    · intro e he
      simp only [Finset.coe_filter] at he ⊢
      obtain ⟨he1, he2⟩ := he
      refine ⟨pair_mem he1, ?_⟩
      rw [D.pair_pair]
      have := hne e he1
      omega
    · intro e he
      simp only [Finset.coe_filter] at he ⊢
      obtain ⟨he1, he2⟩ := he
      refine ⟨pair_mem he1, ?_⟩
      rw [D.pair_pair]
      omega
    · intro e _
      exact D.pair_pair e
    · intro e _
      exact D.pair_pair e
  omega

theorem degree_relabel {σ : Equiv.Perm VE} {D D' : VD} (h : IsRelabel σ D D') :
    D'.degree = D.degree := by
  rw [degree_eq, degree_eq, ends_eq_map h, Finset.card_map]

theorem degree_union {D E F : VD} (h : IsDisjUnion D E F) :
    F.degree = D.degree + E.degree := by
  obtain ⟨hdisj, hF, -, -⟩ := h
  have hFe : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [hF, Finset.mem_union]
  have hc : F.ends.card = D.ends.card + E.ends.card := by
    rw [hFe, Finset.card_union_of_disjoint hdisj]
  have h1 := card_ends D
  have h2 := card_ends E
  have h3 := two_dvd_card D
  have h4 := two_dvd_card E
  rw [degree_eq, degree_eq, degree_eq, hc]
  omega

section Maps

variable {K : Type*} [Field K] [CharZero K] (f : ι → ι → ι → K) (Ω : ι → ι → K)

/-- `W(D) h^{deg D}`. -/
def diagramSeries (D : VD) : PowerSeries K :=
  PowerSeries.C (tensorWeight f Ω D) * PowerSeries.X ^ D.degree

/-- The weight on `A_f(∅)`: the relators are killed (renaming by cyclic symmetry, AS by
antisymmetry, IHX by the contracted Jacobi identity; no STU relator on the empty skeleton), and
disjoint union goes to the product. -/
def quotMap (hf : ∀ a b d, f b d a = f a b d) (hf' : ∀ a b d, f a d b = - f a b d)
    (hΩ : ∀ i j, Ω i j = Ω j i)
    (hJ : ∀ x y z t, ∑ p, ∑ q,
      Ω p q * (f p x y * f q z t + f p z x * f q y t + f p y z * f q x t) = 0) :
    JacobiAlgebra K Empty →ₐ[K] PowerSeries K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (diagramSeries f Ω), by
    intro x y h
    cases h with
    | @union D E F hu =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      simp only [diagramSeries, tensorWeight_union f Ω hu, degree_union hu, map_mul, pow_add]
      ring
    | @empty D hD =>
      rw [FreeAlgebra.lift_ι_apply, map_one, diagramSeries, tensorWeight_of_ends_eq_empty f Ω hD,
        degree_eq, hD]
      simp
    | @relator r hr =>
      rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
      cases hr with
      | @iso D D' hiso =>
        simp only [map_sub, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, diagramSeries]
        obtain ⟨σ, hσ, -⟩ := id hiso
        rw [tensorWeight_iso f Ω hf hΩ hiso, degree_relabel hσ, sub_self]
      | @as D D' _ has =>
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, diagramSeries]
        obtain ⟨v, -, hσ⟩ := id has
        rw [tensorWeight_as f Ω hf' hΩ has, degree_relabel hσ, map_neg, neg_mul, add_neg_cancel]
      | @ihx D₁ D₂ D₃ _ hihx =>
        simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
          AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply, diagramSeries]
        obtain ⟨u, w, -, -, hσ₂, hσ₃⟩ := id hihx
        rw [degree_relabel hσ₃, degree_relabel hσ₂, ← add_mul, ← add_mul, ← map_add, ← map_add,
          tensorWeight_ihx f Ω hΩ hJ hihx, map_zero, zero_mul]
      | @stu S T U hstu =>
        obtain ⟨-, j, -⟩ := hstu
        exact (j.elim (fun i => i.elim0) fun i => i.elim0 : False).elim⟩

variable (hf : ∀ a b d, f b d a = f a b d) (hf' : ∀ a b d, f a d b = - f a b d)
  (hΩ : ∀ i j, Ω i j = Ω j i)
  (hJ : ∀ x y z t, ∑ p, ∑ q,
    Ω p q * (f p x y * f q z t + f p z x * f q y t + f p y z * f q x t) = 0)

theorem quotMap_mk (D : VD) :
    quotMap f Ω hf hf' hΩ hJ (RingQuot.mkAlgHom K (AlgRel K Empty) (FreeAlgebra.ι K D)) =
      diagramSeries f Ω D := by
  rw [quotMap, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem coeff_quotMap_of_mem {n : ℕ} {a : JacobiAlgebra K Empty}
    (ha : a ∈ JacobiAlgebra.degreeIdeal K Empty n) {i : ℕ} (hi : i < n) :
    PowerSeries.coeff i (quotMap f Ω hf hf' hΩ hJ a) = 0 := by
  have hle : JacobiAlgebra.degreeIdeal K Empty n ≤
      (Ideal.span {(PowerSeries.X : PowerSeries K) ^ n}).comap (quotMap f Ω hf hf' hΩ hJ) := by
    rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, quotMap_mk, Ideal.mem_span_singleton, diagramSeries]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hD) _
  have := hle ha
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at this
  exact PowerSeries.X_pow_dvd_iff.1 this i hi

/-- A representative of a class modulo degree `≥ n`. -/
def rep {n : ℕ} (y : JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) :
    JacobiAlgebra K Empty :=
  (Ideal.Quotient.mk_surjective y).choose

theorem mk_rep {n : ℕ} (y : JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) :
    Ideal.Quotient.mk _ (rep y) = y :=
  (Ideal.Quotient.mk_surjective y).choose_spec

/-- The weight on the completion: the `hⁿ`-coefficient read from the truncation below
degree `n + 1`. -/
def complFun (x : VacuumJacobiAlgebra K) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff n (quotMap f Ω hf hf' hΩ hJ
    (rep ((x : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))))

theorem coeff_complFun (x : VacuumJacobiAlgebra K) (a : JacobiAlgebra K Empty) (m : ℕ)
    (ha : Ideal.Quotient.mk _ a =
      (x : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) m)
    (n : ℕ) (hn : n < m) :
    PowerSeries.coeff n (complFun f Ω hf hf' hΩ hJ x) =
      PowerSeries.coeff n (quotMap f Ω hf hf' hΩ hJ a) := by
  rw [complFun, PowerSeries.coeff_mk]
  have hx := x.2 (n + 1) m hn
  rw [← ha, Ideal.Quotient.factor_mk] at hx
  have h := mk_rep ((x : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))
  rw [← hx, Ideal.Quotient.eq] at h
  have := coeff_quotMap_of_mem f Ω hf hf' hΩ hJ h (Nat.lt_succ_self n)
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [← hx]
  exact this

/-- The weight on the completion, an algebra map. -/
def complMap : VacuumJacobiAlgebra K →ₐ[K] PowerSeries K where
  toFun := complFun f Ω hf hf' hΩ hJ
  map_one' := by
    ext n
    rw [coeff_complFun f Ω hf hf' hΩ hJ 1 1 (n + 1) (by rw [map_one]; rfl) n n.lt_succ_self,
      map_one]
  map_mul' x y := by
    ext n
    set a := rep ((x : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))
    set b := rep ((y : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))
    rw [coeff_complFun f Ω hf hf' hΩ hJ (x * y) (a * b) (n + 1)
      (by rw [map_mul, mk_rep, mk_rep]; rfl) n n.lt_succ_self, map_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h1 : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    rw [coeff_complFun f Ω hf hf' hΩ hJ x a (n + 1) (mk_rep _) ij.1 (by omega),
      coeff_complFun f Ω hf hf' hΩ hJ y b (n + 1) (mk_rep _) ij.2 (by omega)]
  map_zero' := by
    ext n
    rw [coeff_complFun f Ω hf hf' hΩ hJ 0 0 (n + 1) (by rw [map_zero]; rfl) n n.lt_succ_self,
      map_zero]
  map_add' x y := by
    ext n
    set a := rep ((x : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))
    set b := rep ((y : ∀ n, JacobiAlgebra K Empty ⧸ JacobiAlgebra.degreeIdeal K Empty n) (n + 1))
    rw [coeff_complFun f Ω hf hf' hΩ hJ (x + y) (a + b) (n + 1)
      (by rw [map_add, mk_rep, mk_rep]; rfl) n n.lt_succ_self]
    simp only [map_add]
    rw [coeff_complFun f Ω hf hf' hΩ hJ x a (n + 1) (mk_rep _) n n.lt_succ_self,
      coeff_complFun f Ω hf hf' hΩ hJ y b (n + 1) (mk_rep _) n n.lt_succ_self]
  commutes' r := by
    ext n
    rw [coeff_complFun f Ω hf hf' hΩ hJ _ (algebraMap K _ r) (n + 1)
      (by rw [Ideal.Quotient.mk_algebraMap]; rfl) n n.lt_succ_self, AlgHom.commutes]

end Maps

section Lie

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] {ιb : Type*}
  [Fintype ιb] [DecidableEq ιb] [Inhabited ιb] (b : Module.Basis ιb K L)
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x)
  (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)

include hs hi in
theorem lie_cyclic (i j l : ιb) :
    B ⁅b j, b l⁆ (b i) = B ⁅b i, b j⁆ (b l) := by
  rw [hs, hi]

include hs hi in
theorem lie_anti (i j l : ιb) :
    B ⁅b i, b l⁆ (b j) = - B ⁅b i, b j⁆ (b l) := by
  rw [hi, hi, ← lie_skew, map_neg]

include hs in
theorem gram_inv_symm (i j : ιb) :
    (LinearMap.BilinForm.toMatrix b B)⁻¹ i j = (LinearMap.BilinForm.toMatrix b B)⁻¹ j i := by
  have hT : (LinearMap.BilinForm.toMatrix b B).transpose = LinearMap.BilinForm.toMatrix b B := by
    ext p q
    rw [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply, hs]
  calc (LinearMap.BilinForm.toMatrix b B)⁻¹ i j
        = ((LinearMap.BilinForm.toMatrix b B)⁻¹).transpose j i := rfl
    _ = ((LinearMap.BilinForm.toMatrix b B).transpose)⁻¹ j i := by
        rw [Matrix.transpose_nonsing_inv]
    _ = _ := by rw [hT]

include hB hs in
theorem sum_gram_inv (v : L) (q : ιb) :
    ∑ p, B (b p) v * (LinearMap.BilinForm.toMatrix b B)⁻¹ p q = b.repr v q := by
  set G := LinearMap.BilinForm.toMatrix b B
  have hdet : IsUnit G.det :=
    isUnit_iff_ne_zero.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB)
  have hv : ∀ p, B (b p) v = ∑ r, b.repr v r * G r p := fun p => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, G, LinearMap.BilinForm.toMatrix_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [hs]
  simp only [hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ r, ∑ p, b.repr v r * G r p * G⁻¹ p q = b.repr v r * (G * G⁻¹) r q := fun r => by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [h1, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

include hB hs hi in
theorem sum_contract (x y z t : ιb) :
    ∑ p, ∑ q, (LinearMap.BilinForm.toMatrix b B)⁻¹ p q *
      (B ⁅b p, b x⁆ (b y) * B ⁅b q, b z⁆ (b t)) = B ⁅⁅b x, b y⁆, b z⁆ (b t) := by
  have h1 : ∀ p q, (LinearMap.BilinForm.toMatrix b B)⁻¹ p q *
      (B ⁅b p, b x⁆ (b y) * B ⁅b q, b z⁆ (b t)) =
      (B (b p) ⁅b x, b y⁆ * (LinearMap.BilinForm.toMatrix b B)⁻¹ p q) *
        B ⁅b q, b z⁆ (b t) := fun p q => by
    rw [hi]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_gram_inv b B hB hs]
  conv_rhs => rw [← b.sum_repr ⁅b x, b y⁆]
  simp only [sum_lie, smul_lie, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

include hB hs hi in
theorem sum_jacobi (x y z t : ιb) :
    ∑ p, ∑ q, (LinearMap.BilinForm.toMatrix b B)⁻¹ p q *
      (B ⁅b p, b x⁆ (b y) * B ⁅b q, b z⁆ (b t) + B ⁅b p, b z⁆ (b x) * B ⁅b q, b y⁆ (b t) +
        B ⁅b p, b y⁆ (b z) * B ⁅b q, b x⁆ (b t)) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib, sum_contract b B hB hs hi]
  rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add]
  have hj := lie_jacobi (b x) (b y) (b z)
  have e1 : ⁅⁅b x, b y⁆, b z⁆ = -⁅b z, ⁅b x, b y⁆⁆ := (lie_skew _ _).symm
  have e2 : ⁅⁅b z, b x⁆, b y⁆ = -⁅b y, ⁅b z, b x⁆⁆ := (lie_skew _ _).symm
  have e3 : ⁅⁅b y, b z⁆, b x⁆ = -⁅b x, ⁅b y, b z⁆⁆ := (lie_skew _ _).symm
  have : ⁅⁅b x, b y⁆, b z⁆ + ⁅⁅b z, b x⁆, b y⁆ + ⁅⁅b y, b z⁆, b x⁆ = 0 := by
    calc _ = -(⁅b x, ⁅b y, b z⁆⁆ + ⁅b y, ⁅b z, b x⁆⁆ + ⁅b z, ⁅b x, b y⁆⁆) := by
          rw [e1, e2, e3]; abel
      _ = 0 := by rw [hj, neg_zero]
  rw [this, map_zero, LinearMap.zero_apply]

/-- The weight map of a Lie algebra with a basis and a nondegenerate invariant symmetric form,
over a field of characteristic `0`. `WeightMap` reads its edge tensor as the entrywise inverse
`(B(bᵢ, bⱼ))⁻¹` of the Gram matrix (`⁻¹` on `ι → ι → K`); `hG` asks that it agree with the
inverse Gram matrix, as it does for a Gram matrix with one nonzero entry per row. -/
def weightMapOf (hG : ∀ i j, (LinearMap.BilinForm.toMatrix b B i j)⁻¹ =
    (LinearMap.BilinForm.toMatrix b B)⁻¹ i j) : LieAlgebra.WeightMap K L b B where
  nondegenerate := hB
  toAlgHom := complMap (fun i j l => B ⁅b i, b j⁆ (b l))
    (fun i j => (LinearMap.BilinForm.toMatrix b B i j)⁻¹)
    (lie_cyclic b B hs hi) (lie_anti b B hs hi)
    (fun i j => by rw [hG, hG]; exact gram_inv_symm b B hs i j)
    (fun x y z t => by simp only [hG]; exact sum_jacobi b B hB hs hi x y z t)
  map_diagram D := by
    ext n
    erw [coeff_complFun _ _ _ _ _ _ _ _ (n + 1) rfl n n.lt_succ_self]
    rw [quotMap_mk]
    rfl
  coeff_congr x y n h := by
    change PowerSeries.coeff n (complFun _ _ _ _ _ _ x) =
      PowerSeries.coeff n (complFun _ _ _ _ _ _ y)
    rw [complFun, complFun, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    erw [h]

end Lie

section SlTwo

/-- The Lie algebra `sl₂(ℚ)` of traceless `2 × 2` rational matrices. -/
abbrev SlTwo : Type := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)

theorem slTwo_trace (x : SlTwo) :
    (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = - (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 := LinearMap.mem_ker.1 x.2
  rw [Matrix.trace_fin_two] at h
  linarith

/-- The coordinates `x = a e + b f + c h` on `sl₂(ℚ)`, for `e = E₁₂`, `f = E₂₁`,
`h = E₁₁ - E₂₂`. -/
def slTwoEquiv : SlTwo ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![(x : Matrix (Fin 2) (Fin 2) ℚ) 0 1, (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0,
    (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0]
  invFun v := ⟨!![v 2, v 0; v 1, -v 2], LinearMap.mem_ker.2 (by
    simp [Matrix.trace_fin_two])⟩
  map_add' x y := by
    ext i; fin_cases i <;> rfl
  map_smul' r x := by
    ext i; fin_cases i <;> rfl
  left_inv x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slTwo_trace]
  right_inv v := by
    ext i; fin_cases i <;> rfl

/-- The basis `(e, f, h)` of `sl₂(ℚ)`. -/
def slTwoBasis : Module.Basis (Fin 3) ℚ SlTwo := Module.Basis.ofEquivFun slTwoEquiv

theorem slTwoEquiv_lie (x y : SlTwo) : slTwoEquiv ⁅x, y⁆ =
    ![2 * (slTwoEquiv x 2 * slTwoEquiv y 0 - slTwoEquiv x 0 * slTwoEquiv y 2),
      2 * (slTwoEquiv x 1 * slTwoEquiv y 2 - slTwoEquiv x 2 * slTwoEquiv y 1),
      slTwoEquiv x 0 * slTwoEquiv y 1 - slTwoEquiv x 1 * slTwoEquiv y 0] := by
  have hx := slTwo_trace x
  have hy := slTwo_trace y
  ext i
  fin_cases i <;>
  · simp [slTwoEquiv, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two, hx, hy]
    try ring

theorem slTwoEquiv_basis (i : Fin 3) : slTwoEquiv (slTwoBasis i) = Pi.single i 1 := by
  rw [slTwoBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]

theorem slTwoBasis_repr (x : SlTwo) (i : Fin 3) : slTwoBasis.repr x i = slTwoEquiv x i :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

theorem slTwo_gram : LinearMap.BilinForm.toMatrix slTwoBasis (killingForm ℚ SlTwo) =
    !![0, 4, 0; 4, 0, 0; 0, 0, 8] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℚ slTwoBasis, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, slTwoBasis_repr, slTwoEquiv_lie, slTwoEquiv_basis]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem slTwo_gram_inv : (LinearMap.BilinForm.toMatrix slTwoBasis (killingForm ℚ SlTwo))⁻¹ =
    !![0, 1 / 4, 0; 1 / 4, 0, 0; 0, 0, 1 / 8] := by
  rw [slTwo_gram]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The Killing form of `sl₂(ℚ)` is nondegenerate: its Gram matrix on `(e, f, h)` has
determinant `-128`. -/
theorem slTwo_killing_nondegenerate : (killingForm ℚ SlTwo).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero slTwoBasis, slTwo_gram]
  rw [Matrix.det_fin_three]
  simp [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two]

/-- On `(e, f, h)` the entrywise inverse of the Killing Gram matrix is its inverse matrix. -/
theorem slTwo_gram_inv_apply (i j : Fin 3) :
    (LinearMap.BilinForm.toMatrix slTwoBasis (killingForm ℚ SlTwo) i j)⁻¹ =
      (LinearMap.BilinForm.toMatrix slTwoBasis (killingForm ℚ SlTwo))⁻¹ i j := by
  rw [slTwo_gram_inv, slTwo_gram]
  fin_cases i <;> fin_cases j <;> simp

/-- The weight map `W_{sl₂} : A(∅) → ℚ⟦h⟧` of `sl₂(ℚ)` with its Killing form, on the basis
`(e, f, h)` (Gram matrix `[[0, 4, 0], [4, 0, 0], [0, 0, 8]]`): the class of a vacuum diagram `D`
goes to `W(D) h^{deg D}`, `W(D)` the contraction of the structure constants `K([bᵢ, bⱼ], bₗ)`
along `D` with the inverse Gram matrix. It is built here: the weight is invariant under renaming
(cyclic symmetry of `K([x, y], z)`), changes sign under AS (antisymmetry), satisfies IHX (the
contracted Jacobi identity), is multiplicative under disjoint union, and the degree-completed
algebra maps through the truncations. -/
def slTwoWeightMap :
    LieAlgebra.WeightMap ℚ SlTwo slTwoBasis (killingForm ℚ SlTwo) :=
  weightMapOf slTwoBasis (killingForm ℚ SlTwo) slTwo_killing_nondegenerate
    (LieModule.traceForm_comm ℚ SlTwo SlTwo) (LieModule.traceForm_apply_lie_apply ℚ SlTwo SlTwo)
    slTwo_gram_inv_apply

end SlTwo

end QT.Witnesses.Topology.ThreeManifold.HomologySphere.WeightSystem
