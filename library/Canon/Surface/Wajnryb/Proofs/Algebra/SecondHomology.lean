/-
The second homology of a group presented by Wajnryb's relations.
-/
import Canon.Lemmas.GroupHomology.UniversalCocycle
import Canon.Surface.Wajnryb.Proofs.Algebra.NormalLiftKernel

/-!
# The second homology of a group presented by Wajnryb's relations

Let `x` generate `G` and be universal for Wajnryb's relations in genus `g ≥ 3`.  In the extension
of a two-cocycle the chain class of the normal lifts has a fibre value, the chain value of the
cocycle.  For the universal cocycle this is a cycle class; for `g ≥ 4` it generates the classes
of cycles, and for `g ≥ 3` a cocycle in an abelian group without elements of order two is a
coboundary when its chain value is zero.  So one integer cocycle with non-zero chain value gives
the second homology and cohomology.

## Main definitions

* `Surface.Wajnryb.Relations.chainValue`: the chain value of a cocycle.

## Main statements

* `Surface.Wajnryb.Relations.cycle_mem_zmultiples`: cycles in genus four and more.
* `Surface.Wajnryb.Relations.exists_primitive_of_chainValue`: the coboundary criterion.
* `Surface.Wajnryb.Relations.exists_generator`: the generator of the two-cocycles up to
  coboundaries.
-/

open GroupTwoCocycle GroupHomologyTwo MonoidHom
open Finsupp (linearCombination)

namespace Surface.Wajnryb

variable {G : Type} [Group G] {g : ℕ} {x : ℕ → G} {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The chain class depends only on the first five members. -/
theorem chainClass_congr {E : Type*} [Group E] {X Y : ℕ → E} (h : ∀ i ≤ 4, Y i = X i) :
    chainClass Y = chainClass X := by
  simp [chainClass, otherWord, otherMover, h 0, h 1, h 2, h 3, h 4]

/-- A homomorphism to a commutative group kills normal lifts. -/
theorem IsNormalLift.map_eq_one {E : Type*} [Group E] {p : E →* G} {X : ℕ → E}
    (L : IsNormalLift g p x X) (hg : 3 ≤ g) {M : Type*} [CommGroup M] (f : E →* M) :
    ∀ i ≤ 2 * g, f (X i) = 1 := by
  have hb : ∀ {a b : M}, a * b * a = b * a * b → a = b := fun {a b} h => by
    rw [mul_comm a b] at h
    exact mul_left_cancel h
  have hall : ∀ i, 1 ≤ i → i ≤ 2 * g → f (X i) = f (X 1) := fun i hi hi' => by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih (by omega)]
      exact (hb (by simpa only [map_mul] using congrArg f (L.braid i hi hi'))).symm
  have h0 : f (X 0) = f (X 1) :=
    (hb (by simpa only [map_mul] using congrArg f L.braid_zero)).trans
      (hall 4 (by omega) (by omega))
  have hl : ∀ k, f (lanternWord X k) = f (X 1) := fun k => by
    fin_cases k <;> simp [lanternWord, h0]
  have h1 : f (X 1) = 1 := by
    have e := congrArg f L.lantern
    simp only [map_mul, hl, h0, hall 3 (by omega) (by omega), hall 5 (by omega) (by omega)] at e
    exact left_eq_mul.1 e
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [h0, h1]
  · rw [hall i h hi, h1]

/-- The fibre value of a power. -/
theorem fiber_zpow (c : GroupTwoCocycle G A) {a : Ext c} (ha : a.base = 1) (n : ℤ) :
    Ext.fiber (a ^ n) = n • Ext.fiber a := by
  have h := congrArg Multiplicative.toAdd
    (map_zpow (Ext.fiberHom c) (⟨a, ha⟩ : (Ext.proj c).ker) n)
  simpa [Ext.fiberHom, toAdd_zpow] using h

/-- A cocycle that is a combination of two others and a coboundary has the combined values on
cycles. -/
theorem chainEval_of_combination {c d u : GroupTwoCocycle G A} {k : ℤ} {b : G → A}
    (h : ∀ a a', c a a' = d a a' + k • u a a' + (b a + b a' - b (a * a'))) {z : G × G →₀ ℤ}
    (hz : boundaryHom z = 0) : chainEval c z = chainEval d z + k • chainEval u z := by
  suffices e : ∀ w, chainEval c w = chainEval d w + k • chainEval u w +
      linearCombination ℤ b (boundaryHom w) by
    rw [e, hz, map_zero, add_zero]
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]; abel
  | single p n =>
    obtain ⟨a, a'⟩ := p
    simp only [chainEval_single, boundaryHom_single, map_add, map_sub,
      Finsupp.linearCombination_single, h, smul_add, smul_sub, smul_comm k n]
    abel

namespace Relations

variable (R : Relations g x)

/-- The chain value of a cocycle: the fibre value of the chain class of normal lifts to its
extension. -/
noncomputable def chainValue (c : GroupTwoCocycle G A) : A :=
  Ext.fiber (chainClass
    (R.exists_isNormalLift (p := Ext.proj c) Ext.proj_surjective Ext.ker_proj_le_center).choose)

/-- Any normal lifts give the chain value. -/
theorem chainValue_eq {c : GroupTwoCocycle G A} {X : ℕ → Ext c}
    (L : IsNormalLift g (Ext.proj c) x X) : R.chainValue c = Ext.fiber (chainClass X) := by
  have h3 := R.three_le
  have M := (R.exists_isNormalLift (p := Ext.proj c) Ext.proj_surjective
    Ext.ker_proj_le_center).choose_spec
  exact congrArg Ext.fiber (chainClass_congr fun i hi =>
    L.unique R Ext.ker_proj_le_center M i (by omega))

/-- The chain value follows homomorphisms of coefficients. -/
theorem chainValue_comp (c : GroupTwoCocycle G A) (f : A →+ B) :
    R.chainValue (c.comp f) = f (R.chainValue c) := by
  obtain ⟨X, L⟩ := R.exists_isNormalLift (p := Ext.proj c) Ext.proj_surjective
    Ext.ker_proj_le_center
  rw [R.chainValue_eq L,
    R.chainValue_eq (L.comp (p' := Ext.proj (c.comp f)) (Ext.map c f) rfl), ← map_chainClass,
    Ext.fiber_map]

/-- **The chain value is the evaluation at one class.** -/
theorem eval_chainValue (c : GroupTwoCocycle G A) :
    eval c (R.chainValue (universal G)) = R.chainValue c := by
  rw [← R.chainValue_comp, universal_comp_eval]

/-- The universal chain value is a cycle. -/
theorem classBoundary_chainValue : classBoundary (R.chainValue (universal G)) = 0 := by
  have h3 := R.three_le
  obtain ⟨X, L⟩ := R.exists_isNormalLift (p := Ext.proj (universal G)) Ext.proj_surjective
    Ext.ker_proj_le_center
  rw [R.chainValue_eq L]
  refine classBoundary_fiber (L.map_chainClass_eq_one R) ?_
  have := L.map_eq_one h3 toChainsOne
  simp [chainClass, otherWord, otherMover, this 0 (by omega), this 1 (by omega),
    this 2 (by omega), this 3 (by omega)]

/-- Evaluation of the chain value on a representing cycle. -/
theorem exists_cycle_chainValue : ∃ z : G × G →₀ ℤ, boundaryHom z = 0 ∧
    ∀ {A : Type} [AddCommGroup A] (c : GroupTwoCocycle G A), R.chainValue c = chainEval c z := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (R.chainValue (universal G))
  refine ⟨z, ?_, fun c => ?_⟩
  · rw [← classBoundary_mk, hz]
    exact R.classBoundary_chainValue
  · rw [← R.eval_chainValue c, ← hz, eval_mk]

variable (htop : Subgroup.closure (x '' Set.Iic (2 * g)) = ⊤)
  (huniv : ∀ {Q : Type} [Group Q] (y : ℕ → Q), Relations g y →
    ∃ f : G →* Q, ∀ i ≤ 2 * g, f (x i) = y i)
include R htop huniv

/-- The normal lifts generate a subgroup onto the group, with fibre values over one the multiples
of the chain value. -/
theorem exists_subgroup (c : GroupTwoCocycle G A)
    (h : 4 ≤ g ∨ ∀ a : A, a + a = 0 → a = 0) :
    ∃ S : Subgroup (Ext c), (∀ a, ∃ e ∈ S, e.base = a) ∧
      ∀ e ∈ S, e.base = 1 → Ext.fiber e ∈ AddSubgroup.zmultiples (R.chainValue c) := by
  obtain ⟨X, L⟩ := R.exists_isNormalLift (p := Ext.proj c) Ext.proj_surjective
    Ext.ker_proj_le_center
  refine ⟨Subgroup.closure (X '' Set.Iic (2 * g)), fun a => ?_, fun e he hb => ?_⟩
  · have : a ∈ (Subgroup.closure (X '' Set.Iic (2 * g))).map (Ext.proj c) := by
      rw [MonoidHom.map_closure, Set.image_image,
        Set.image_congr (g := x) fun i (hi : i ∈ Set.Iic (2 * g)) => L.map i hi, htop]
      exact Subgroup.mem_top a
    obtain ⟨e, he, rfl⟩ := this
    exact ⟨e, he, rfl⟩
  · have h' : 4 ≤ g ∨ ∀ z : Ext c, Ext.proj c z = 1 → z * z = 1 → z = 1 := h.imp id
      fun h z hz hzz => (Ext.eq_one_iff_fiber hz).2 (h _ (by
        rw [← Ext.fiber_mul hz hz, hzz]
        exact (Ext.eq_one_iff_fiber rfl).1 rfl))
    obtain ⟨n, rfl⟩ :=
      L.mem_zpowers_chainClass R Ext.ker_proj_le_center huniv h' he hb
    refine ⟨n, ?_⟩
    show n • R.chainValue c = _
    rw [R.chainValue_eq L]
    exact (fiber_zpow c (L.map_chainClass_eq_one R) n).symm

/-- **Cycles in genus four and more.** Their classes are the multiples of the chain value. -/
theorem cycle_mem_zmultiples (hg : 4 ≤ g) {z : Coeff G} (hz : classBoundary z = 0) :
    z ∈ AddSubgroup.zmultiples (R.chainValue (universal G)) := by
  obtain ⟨S, hS, hZ⟩ := R.exists_subgroup htop huniv (universal G) (Or.inl hg)
  exact mk_mem_of_section S hS _ hZ hz

/-- **Coboundary criterion.** A cocycle with chain value zero is a coboundary. -/
theorem exists_primitive_of_chainValue (c : GroupTwoCocycle G A)
    (h : 4 ≤ g ∨ ∀ a : A, a + a = 0 → a = 0) (hc : R.chainValue c = 0) :
    ∃ b : G → A, ∀ a a', c a a' = b a + b a' - b (a * a') := by
  obtain ⟨S, hS, hZ⟩ := R.exists_subgroup htop huniv c h
  obtain ⟨b, hb⟩ := c.exists_primitive S hS _ hZ
  refine ⟨b, fun a a' => sub_eq_zero.1 ?_⟩
  obtain ⟨n, hn⟩ := hb a a'
  rw [← hn]
  simp [hc]

/-- **The generator.** An integer cocycle with chain value `n ≠ 0` is, up to a coboundary, `n`
times a cocycle `u` with chain value one, and every integer cocycle is, up to a coboundary, the
multiple of `u` by its chain value. -/
theorem exists_generator (c : GroupTwoCocycle G ℤ) (hn : R.chainValue c ≠ 0) :
    ∃ u : GroupTwoCocycle G ℤ, R.chainValue u = 1 ∧ ∀ w : GroupTwoCocycle G ℤ, ∃ b : G → ℤ,
      ∀ a a', w a a' = R.chainValue w * u a a' + (b a + b a' - b (a * a')) := by
  have h2 : 4 ≤ g ∨ ∀ a : ℤ, a + a = 0 → a = 0 := Or.inr fun a ha => by omega
  obtain ⟨S, hS, hZ⟩ := R.exists_subgroup htop huniv c h2
  obtain ⟨b, hb⟩ := c.exists_primitive S hS _ hZ
  choose q hq using hb
  have hq' : ∀ a a', c a a' = R.chainValue c * q a a' + (b a + b a' - b (a * a')) := fun a a' => by
    have h : q a a' • R.chainValue c = c a a' - (b a + b a' - b (a * a')) := hq a a'
    rw [smul_eq_mul, mul_comm] at h
    omega
  let u : GroupTwoCocycle G ℤ :=
    ⟨q, fun a a' a'' => mul_left_cancel₀ hn (by
      have := c.map_assoc a a' a''
      rw [hq', hq', hq', hq', mul_assoc a a' a''] at this
      rw [mul_add, mul_add]
      omega)⟩
  obtain ⟨z, hz, hev⟩ := R.exists_cycle_chainValue
  let zero : GroupTwoCocycle G ℤ := ⟨fun _ _ => 0, fun _ _ _ => rfl⟩
  have hzero : chainEval zero z = 0 := by
    have : chainEval zero = 0 := Finsupp.addHom_ext fun ⟨a, a'⟩ n => by
      rw [chainEval_single]
      exact smul_zero n
    rw [this]
    rfl
  have hu : R.chainValue u = 1 := by
    have e := chainEval_of_combination (c := c) (d := zero) (u := u) (k := R.chainValue c) (b := b)
      (fun a a' => by simpa [zero, u] using hq' a a') hz
    rw [hzero, zero_add, smul_eq_mul, ← hev c, ← hev u] at e
    exact (mul_eq_left₀ hn).1 e.symm
  refine ⟨u, hu, fun w => ?_⟩
  let d : GroupTwoCocycle G ℤ :=
    ⟨fun a a' => w a a' - R.chainValue w * u a a', fun a a' a'' => by
      have := w.map_assoc a a' a''
      have := congrArg (R.chainValue w * ·) (u.map_assoc a a' a'')
      simp only [mul_add] at this
      omega⟩
  have hd : R.chainValue d = 0 := by
    have e := chainEval_of_combination (c := w) (d := d) (u := u) (k := R.chainValue w) (b := 0)
      (fun a a' => by simp [d]) hz
    rw [← hev w, ← hev d, ← hev u, hu, smul_eq_mul, mul_one] at e
    omega
  obtain ⟨b', hb'⟩ := R.exists_primitive_of_chainValue htop huniv d h2 hd
  refine ⟨b', fun a a' => ?_⟩
  have h : w a a' - R.chainValue w * u a a' = b' a + b' a' - b' (a * a') := hb' a a'
  omega

end Relations

end Surface.Wajnryb
