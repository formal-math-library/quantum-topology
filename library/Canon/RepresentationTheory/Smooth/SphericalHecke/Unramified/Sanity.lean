import Canon.RepresentationTheory.Compact.PeterWeyl
import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Smooth.SphericalHecke.Unramified
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Clopen

open Matrix MeasureTheory
open scoped ENNReal

section Top

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

/-- A sum over `G ⧸ G` is its value at the one coset. -/
theorem finsum_quotient_top {M : Type*} [AddCommMonoid M] (F : G ⧸ (⊤ : Subgroup G) → M) :
    ∑ᶠ y, F y = F 1 := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  exact finsum_eq_single F 1 fun y hy => absurd (Subsingleton.elim y 1) hy

/-- The elements of `H(G, G)` are constant. -/
theorem eq_of_mem_heckeAlgebra_top {f : G → R} (hf : f ∈ (⊤ : Subgroup G).heckeAlgebra R)
    (g : G) : f g = f 1 := by
  simpa only [mul_one] using hf.1 g (Subgroup.mem_top g) 1

/-- The constants lie in `H(G, G)`. -/
theorem const_mem_heckeAlgebra_top (c : R) :
    (fun _ : G => c) ∈ (⊤ : Subgroup G).heckeAlgebra R := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, Set.subsingleton_of_subsingleton.finite⟩

/-- A sum over `G ⧸ ⊥` is the sum over `G`. -/
theorem finsum_quotient_bot {M : Type*} [AddCommMonoid M] (F : G → M) :
    ∑ᶠ y : G ⧸ (⊥ : Subgroup G), F y.out = ∑ᶠ g, F g := by
  have hout : ∀ y : G ⧸ (⊥ : Subgroup G), y.out = QuotientGroup.quotientBot y := by
    intro y
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    rfl
  simp_rw [hout]
  exact finsum_comp_equiv QuotientGroup.quotientBot.toEquiv

end Top

namespace Representation

/-- The character `n ↦ 2ⁿ` of `ℤ` on `ℚ`. -/
noncomputable def powTwoRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := (2 : ℚ) ^ n.toAdd • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [zpow_add₀ (two_ne_zero' ℚ), mul_comm]

/-- `n ↦ 2ⁿ` is unramified for `K = ⊥` (every vector is fixed) although it has no nonzero
`ℤ`-invariant vector: fixity is asked of `K`, not of `G`. -/
theorem isUnramified_powTwoRep_bot : powTwoRep.IsSphericalUnramified ⊥ := by
  intro h
  have h1 : (1 : ℚ) ∈ powTwoRep.sphericalVectors ⊥ := by
    rw [sphericalVectors, mem_invariants]
    rintro ⟨x, hx⟩
    rw [Subgroup.mem_bot] at hx
    subst hx
    simp
  rw [h] at h1
  exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

/-- Non-instance: `n ↦ 2ⁿ` with `K = ℤ` has no nonzero `K`-fixed vector
(`2v = v ⇒ v = 0`). -/
theorem not_isUnramified_powTwoRep_top : ¬ powTwoRep.IsSphericalUnramified ⊤ := by
  refine not_not.mpr ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
  rw [sphericalVectors, mem_invariants] at hv
  have := hv ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  simp [powTwoRep] at this
  linarith

/-- The trivial representation on `ℚ` of any topological group is smooth and unramified. -/
theorem isSmoothUnramified_trivial {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) :
    (trivial ℚ G ℚ).IsSmoothUnramified K := by
  refine ⟨fun v => by simp, fun h => ?_⟩
  have h1 : (1 : ℚ) ∈ (trivial ℚ G ℚ).sphericalVectors K := by
    rw [sphericalVectors, mem_invariants]
    intro x
    simp
  rw [h] at h1
  exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

/-- Over `ℂ` and for a topological group, the smoothness conjunct of `IsSmoothUnramified`
(every stabiliser open) is `Representation.IsSmooth` (every vector fixed by an open
subgroup). -/
theorem forall_isOpen_stabilizer_iff_isSmooth {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    (∀ v : V, IsOpen {g : G | ρ g v = v}) ↔ ρ.IsSmooth := by
  let S : V → Subgroup G := fun v =>
    { carrier := {g | ρ g v = v}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
        rw [hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  constructor
  · intro h v
    exact ⟨S v, h v, fun _ hk => hk⟩
  · intro h v
    obtain ⟨K, hK, hKv⟩ := h v
    exact Subgroup.isOpen_mono (H₂ := S v) (fun k hk => hKv k hk) hK

/-- Over `ℂ`, smooth unramified is `Representation.IsSmooth` plus a nonzero `K`-fixed vector. -/
theorem isSmoothUnramified_iff_isSmooth {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (K : Subgroup G) : ρ.IsSmoothUnramified K ↔ ρ.IsSmooth ∧ ρ.IsSphericalUnramified K :=
  and_congr_left' (forall_isOpen_stabilizer_iff_isSmooth ρ)

/-- The circle acting on `ℂ` by multiplication. -/
noncomputable def circleRep : Representation ℂ Circle ℂ where
  toFun z := (z : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- Non-instance: `S¹` acting on `ℂ` by multiplication has all vectors fixed by `K = 1` but is
not smooth (the stabiliser `{1}` of `1` is not open in the connected circle). -/
theorem not_isSmoothUnramified_circleRep : ¬ circleRep.IsSmoothUnramified ⊥ := by
  rintro ⟨h, -⟩
  have hs : {z : Circle | circleRep z 1 = 1} = {1} := by
    ext z
    simp [circleRep, Circle.coe_eq_one]
  have hc : IsClopen ({1} : Set Circle) := ⟨isClosed_singleton, by rw [← hs]; exact h 1⟩
  rcases isClopen_iff.mp hc with h0 | h0
  · exact Set.singleton_ne_empty (1 : Circle) h0
  · have : Circle.exp Real.pi ∈ ({1} : Set Circle) := h0 ▸ Set.mem_univ _
    exact Circle.exp_pi_ne_one this

/-- An element `g` of `GL_n(F)` lies in `GL_n(O)` if and only if its matrix has entries in `O`
and its inverse also has entries in `O`. -/
theorem _root_.Subring.mem_generalLinearGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [CommRing F] (O : Subring F) (g : GL n F) :
    g ∈ O.generalLinearGroup n ↔ (∀ i j, (g : Matrix n n F) i j ∈ O) ∧
      ∀ i j, ((g⁻¹ : GL n F) : Matrix n n F) i j ∈ O := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · exact (h : Matrix n n O) i j |>.2
    · rw [← map_inv]; exact ((h⁻¹ : GL n O) : Matrix n n O) i j |>.2
  · rintro ⟨h₁, h₂⟩
    let A : Matrix n n O := Matrix.of fun i j => ⟨_, h₁ i j⟩
    let B : Matrix n n O := Matrix.of fun i j => ⟨_, h₂ i j⟩
    have hA : A.map O.subtype = (g : Matrix n n F) := by ext i j; rfl
    have hB : B.map O.subtype = ((g⁻¹ : GL n F) : Matrix n n F) := by ext i j; rfl
    have hinj : Function.Injective (fun M : Matrix n n O => M.map O.subtype) :=
      Matrix.map_injective Subtype.val_injective
    have hAB : A * B = 1 := hinj (by
      simp only [Matrix.map_mul (f := O.subtype), hA, hB,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.mul_inv)
    have hBA : B * A = 1 := hinj (by
      simp only [Matrix.map_mul (f := O.subtype), hA, hB,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_mul)
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

/-- The trivial representation of `GL₂(ℚ_p)` on `ℚ` is irreducible. -/
theorem isIrreducible_trivial_rat (p : ℕ) [Fact p.Prime] :
    (trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have h1 : (1 : ℚ) ∈
        (⊤ : Subrepresentation (trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at h1
    exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)
  · rcases eq_bot_or_eq_top S.toSubmodule with hS | hS
    · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
    · exact Or.inr (Subrepresentation.toSubmodule_injective hS)

/-- The trivial representation of `GL₂(ℚ_p)` on `ℚ` is unramified. -/
theorem isUnramifiedGL2_trivial (p : ℕ) [Fact p.Prime] :
    (trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ).IsUnramifiedGL2 p := by
  refine ⟨isIrreducible_trivial_rat p, fun h => ?_⟩
  have h1 : (1 : ℚ) ∈ (trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ).sphericalVectors
      ((PadicInt.subring p).generalLinearGroup (Fin 2)) := by
    rw [sphericalVectors, mem_invariants]
    intro x
    simp
  rw [h] at h1
  exact one_ne_zero ((Submodule.mem_bot ℚ).mp h1)

/-- Degenerate case: no representation on the zero space is an unramified representation of
`GL₂(ℚ_p)`. -/
theorem not_isUnramifiedGL2_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Subsingleton V] (p : ℕ) [Fact p.Prime] (ρ : Representation ℚ (GL (Fin 2) ℚ_[p]) V) :
    ¬ ρ.IsUnramifiedGL2 p :=
  fun h => h.2 ((Submodule.eq_bot_iff _).mpr fun x _ => Subsingleton.elim x 0)

/-- Non-instance: the trivial representation of `GL₂(ℚ_p)` on `ℚ²` has `GL₂(ℤ_p)`-fixed
vectors but is reducible (the line `ℚ × 0` is a subrepresentation), so it is not unramified in
the sense of the source. -/
theorem not_isUnramifiedGL2_trivial_prod (p : ℕ) [Fact p.Prime] :
    ¬ (trivial ℚ (GL (Fin 2) ℚ_[p]) (ℚ × ℚ)).IsUnramifiedGL2 p := by
  rintro ⟨h, -⟩
  let S : Subrepresentation (trivial ℚ (GL (Fin 2) ℚ_[p]) (ℚ × ℚ)) :=
    ⟨LinearMap.ker (LinearMap.snd ℚ ℚ ℚ), fun g v hv => by simpa [trivial_apply] using hv⟩
  rcases h.eq_bot_or_eq_top S with hS | hS
  · have h1 : ((1 : ℚ), (0 : ℚ)) ∈ S.toSubmodule := by simp [S]
    rw [hS] at h1
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).mp h1))
  · have h1 : ((0 : ℚ), (1 : ℚ)) ∈ S.toSubmodule := by rw [hS]; exact Submodule.mem_top
    simp [S] at h1

end Representation

namespace MonoidHom

/-- Convention: the class is that of `σ(Frob)`, not of `σ(Frob)⁻¹`; for `σ = id` on `ℤ` and
`Frob = 1` it is the class of `1`, not of `-1` (conjugacy classes of `ℤ` are points). -/
theorem frobeniusClass_id_ne :
    (MonoidHom.id (Multiplicative ℤ)).frobeniusClassOf (Multiplicative.ofAdd 1) ≠
      ConjClasses.mk (Multiplicative.ofAdd (-1)) := by
  intro h
  have := congrArg Multiplicative.toAdd (ConjClasses.mk_injective h)
  norm_num at this

/-- The class does not depend on the lift of `Frob` when `σ` kills inertia `I`. -/
theorem frobeniusClass_mul_of_le_ker {W L : Type*} [Group W] [Group L] (σ : W →* L)
    {I : Subgroup W} (hI : I ≤ σ.ker) (frob : W) {i : W} (hi : i ∈ I) :
    σ.frobeniusClassOf (frob * i) = σ.frobeniusClassOf frob := by
  simp only [frobeniusClassOf, map_mul, (MonoidHom.mem_ker).mp (hI hi), mul_one]

/-- The class is that of `σ(Frob)` itself: for `σ = id` on `ℤ` and `Frob = 1` it is not the
class of `0`. -/
theorem frobeniusClassOf_id_ne_one :
    (MonoidHom.id (Multiplicative ℤ)).frobeniusClassOf (Multiplicative.ofAdd 1) ≠
      ConjClasses.mk 1 := by
  intro h
  have := congrArg Multiplicative.toAdd (ConjClasses.mk_injective h)
  norm_num at this

end MonoidHom

namespace Representation

/-- The fundamental cocharacter is `diag(t, …, t, 1, …, 1)` (`t` in the first `i` entries). -/
theorem coe_fundamentalCocharacter {F : Type*} [CommRing F] (n i : ℕ) (t : Fˣ) :
    ((GeneralLinearGroup.fundamentalCocharacter F n i t : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun j : Fin n => if (j : ℕ) < i then (t : F) else 1 := by
  have : ((GeneralLinearGroup.fundamentalCocharacter F n i t : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) = Matrix.diagonal fun j : Fin n =>
        (((if (j : ℕ) < i then MonoidHom.id Fˣ else 1 : Fˣ →* Fˣ) t : Fˣ) : F) := rfl
  rw [this]
  congr 1
  funext j
  split_ifs <;> simp

/-- For `GL₂`, the cocharacter with `i = 1` at `ϖ` is `diag(ϖ, 1)` (source: `diag(p, 1)`). -/
theorem coe_fundamentalCocharacter_two_one {F : Type*} [CommRing F] (t : Fˣ) :
    ((GeneralLinearGroup.fundamentalCocharacter F 2 1 t : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = !![(t : F), 0; 0, 1] := by
  rw [coe_fundamentalCocharacter]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `diag(t, …, t)` is central in `GL_n`. -/
theorem fundamentalCocharacter_self_commute {F : Type*} [CommRing F] {n : ℕ} (t : Fˣ)
    (g : GL (Fin n) F) :
    g * GeneralLinearGroup.fundamentalCocharacter F n n t =
      GeneralLinearGroup.fundamentalCocharacter F n n t * g := by
  have hd : (fun j : Fin n => if (j : ℕ) < n then (t : F) else 1) = fun _ => (t : F) :=
    funext fun j => if_pos j.isLt
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_fundamentalCocharacter, hd]
  ext i j
  rw [mul_diagonal, diagonal_mul, mul_comm]

/-- The identity `t ↦ diag(1, …, 1)` is the cocharacter with `i = 0`. -/
theorem fundamentalCocharacter_zero {F : Type*} [CommRing F] (n : ℕ) (t : Fˣ) :
    GeneralLinearGroup.fundamentalCocharacter F n 0 t = 1 := by
  refine Units.ext ?_
  rw [coe_fundamentalCocharacter]
  simp

/-- `diag(p, 1) ∉ GL₂(ℤ_p)`: its inverse has the entry `p⁻¹`, of norm `p > 1`. -/
theorem fundamentalCocharacter_two_one_notMem (p : ℕ) [Fact p.Prime] :
    GeneralLinearGroup.fundamentalCocharacter ℚ_[p] 2 1
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ∉
      (PadicInt.subring p).generalLinearGroup (Fin 2) := by
  rintro ⟨h, hh⟩
  have h00 := (((h⁻¹ : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0).2
  have : ((GeneralLinearGroup.map (PadicInt.subring p).subtype h⁻¹ : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 = (p : ℚ_[p])⁻¹ := by
    rw [map_inv, hh, ← map_inv, coe_fundamentalCocharacter]
    simp
  change ‖(((h⁻¹ : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0 : ℚ_[p])‖
    ≤ 1 at h00
  have he : ((((h⁻¹ : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0 : ℤ_[p]) :
      ℚ_[p]) = (p : ℚ_[p])⁻¹ := this
  rw [he, norm_inv, Padic.norm_p, inv_inv] at h00
  exact absurd h00 (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- The Hecke action of the double coset `K a K` of a central `a` on a `K`-fixed vector is
`ρ(a)`. -/
theorem heckeAct_doubleCoset_of_commute {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (K : Subgroup G) {a : G}
    (ha : ∀ g, g * a = a * g) {v : V} (hv : v ∈ ρ.sphericalVectors K) :
    ρ.heckeAct K ((DoubleCoset.doubleCoset a (K : Set G) K).indicator 1) v = ρ a v := by
  have hvK : ∀ x ∈ K, ρ x v = v := fun x hx => (mem_invariants _ _).mp hv ⟨x, hx⟩
  have hmem : ∀ g, g ∈ DoubleCoset.doubleCoset a (K : Set G) K ↔ (a : G ⧸ K) = g := by
    intro g
    rw [DoubleCoset.mem_doubleCoset, QuotientGroup.eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [ha x]
      simpa [mul_assoc] using K.mul_mem hx hy
    · intro h
      exact ⟨1, K.one_mem, a⁻¹ * g, h, by simp⟩
  rw [heckeAct, finsum_eq_single _ (a : G ⧸ K)]
  · obtain ⟨x, hx'⟩ := QuotientGroup.mk_out_eq_mul K a
    rw [Set.indicator_of_mem ((hmem _).mpr (QuotientGroup.out_eq' _).symm), hx', map_mul,
      Module.End.mul_apply, hvK x x.2]
    simp
  · intro y hy
    rw [Set.indicator_of_notMem (fun h => hy (by rw [(hmem _).mp h, QuotientGroup.out_eq'])),
      zero_smul]

/-- `H_{n,x}` acts on a spherical vector by the central element `diag(ϖ, …, ϖ)`; for `GL₁`
this is the basic case: the single Hecke operator acts on `v_x` by the scalar `π_x(ϖ) = z(π_x)`. -/
theorem heckeOperatorGL_self {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {F : Type*} [Field F] (O : Subring F) (ϖ : Fˣ) (ρ : Representation k (GL (Fin n) F) V)
    (v : ρ.sphericalVectors (O.generalLinearGroup (Fin n))) :
    ρ.heckeOperatorGL O ϖ n v = ρ (GeneralLinearGroup.fundamentalCocharacter F n n ϖ) v :=
  heckeAct_doubleCoset_of_commute ρ _ (fundamentalCocharacter_self_commute ϖ) v.2

/-- `H_{0,p}` is the unit `1_{GL₂(ℤ_p)}` of the Hecke algebra: it fixes every spherical
vector. -/
theorem heckeOperatorGL2_zero {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (p : ℕ)
    [Fact p.Prime] (ρ : Representation k (GL (Fin 2) ℚ_[p]) V)
    (v : ρ.sphericalVectors ((PadicInt.subring p).generalLinearGroup (Fin 2))) :
    ρ.heckeOperatorGL2 p 0 v = v := by
  simp only [heckeOperatorGL2, heckeOperatorGL, Subgroup.cocharacterIndicator,
    fundamentalCocharacter_zero]
  rw [heckeAct_doubleCoset_of_commute ρ _ (fun g => by rw [mul_one, one_mul]) v.2, map_one,
    Module.End.one_apply]

/-- `H_{2,p}` acts on the spherical vector of `π_p` by the central element `diag(p, p)`. -/
theorem heckeOperatorGL2_two {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (p : ℕ)
    [Fact p.Prime] (ρ : Representation k (GL (Fin 2) ℚ_[p]) V)
    (v : ρ.sphericalVectors ((PadicInt.subring p).generalLinearGroup (Fin 2))) :
    ρ.heckeOperatorGL2 p 2 v = ρ (GeneralLinearGroup.fundamentalCocharacter ℚ_[p] 2 2
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))) v :=
  heckeOperatorGL_self _ _ ρ v

section HeckeAct

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (K : Subgroup G)

/-- When `f` is nonzero on finitely many cosets, `heckeAct K f v` is a finite sum over them. -/
theorem heckeAct_eq_sum {f : G → k} {T : Set (G ⧸ K)} (hT : T.Finite)
    (hfT : ∀ y : G ⧸ K, f y.out ≠ 0 → y ∈ T) (v : V) :
    ρ.heckeAct K f v = ∑ y ∈ hT.toFinset, f y.out • ρ y.out v := by
  rw [heckeAct]
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  rw [Set.Finite.coe_toFinset]
  exact hfT y (left_ne_zero_of_smul hy)

/-- For a `0/1`-valued `f` nonzero on infinitely many cosets, `heckeAct K f` vanishes. -/
theorem heckeAct_eq_zero_of_infinite {f : G → k} (hf : ∀ g, f g = 0 ∨ f g = 1)
    (hT : {y : G ⧸ K | f y.out ≠ 0}.Infinite) (v : V) : ρ.heckeAct K f v = 0 := by
  by_cases hv : v = 0
  · simp [heckeAct, hv]
  rw [heckeAct]
  refine finsum_of_infinite_support (hT.mono fun y hy => ?_)
  rw [Function.mem_support]
  rcases hf y.out with h | h
  · exact absurd h hy
  · rw [h, one_smul]
    intro h0
    exact hv (by simpa using congrArg (ρ y.out⁻¹) h0)

/-- `heckeAct K f` is additive for `0/1`-valued `f`. -/
theorem heckeAct_add {f : G → k} (hf : ∀ g, f g = 0 ∨ f g = 1) (v w : V) :
    ρ.heckeAct K f (v + w) = ρ.heckeAct K f v + ρ.heckeAct K f w := by
  by_cases hT : {y : G ⧸ K | f y.out ≠ 0}.Finite
  · simp only [heckeAct_eq_sum ρ K hT (fun y hy => hy), map_add, smul_add,
      Finset.sum_add_distrib]
  · simp only [heckeAct_eq_zero_of_infinite ρ K hf hT, add_zero]

/-- `heckeAct K f` is `k`-homogeneous for `0/1`-valued `f`. -/
theorem heckeAct_smul {f : G → k} (hf : ∀ g, f g = 0 ∨ f g = 1) (c : k) (v : V) :
    ρ.heckeAct K f (c • v) = c • ρ.heckeAct K f v := by
  by_cases hT : {y : G ⧸ K | f y.out ≠ 0}.Finite
  · simp only [heckeAct_eq_sum ρ K hT (fun y hy => hy), map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  · simp only [heckeAct_eq_zero_of_infinite ρ K hf hT, smul_zero]

/-- For `f` left and right `K`-invariant, `heckeAct K f` maps `V^K` to `V^K`. -/
theorem heckeAct_mem_sphericalVectors {f : G → k} (hl : ∀ x ∈ K, ∀ g, f (x * g) = f g)
    (hr : ∀ x ∈ K, ∀ g, f (g * x) = f g) {v : V} (hv : v ∈ ρ.sphericalVectors K) :
    ρ.heckeAct K f v ∈ ρ.sphericalVectors K := by
  have hvK : ∀ x ∈ K, ρ x v = v := fun x hx => (mem_invariants _ _).mp hv ⟨x, hx⟩
  rw [sphericalVectors, mem_invariants]
  rintro ⟨x, hx⟩
  have hinj : Function.Injective (ρ x : V →+ V) := fun a b h => by
    simpa using congrArg (ρ x⁻¹) h
  change (ρ x : V →+ V) (ρ.heckeAct K f v) = _
  rw [heckeAct, AddMonoidHom.map_finsum_of_injective _ hinj]
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm x : Equiv.Perm (G ⧸ K))]
  refine finsum_congr fun z => ?_
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (x * z.out)
  have hz : (MulAction.toPerm x : Equiv.Perm (G ⧸ K)) z = ((x * z.out : G) : G ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' z]
    rfl
  change ρ x (f z.out • ρ z.out v) = _
  rw [hz, hc, hr c c.2, hl x hx, map_mul, Module.End.mul_apply, hvK c c.2, map_smul,
    ← Module.End.mul_apply, ← map_mul]

/-- The indicator of `K a K` is left `K`-invariant. -/
theorem doubleCoset_indicator_mul_left (a : G) {x : G} (hx : x ∈ K) (g : G) :
    (DoubleCoset.doubleCoset a (K : Set G) K).indicator (1 : G → k) (x * g) =
      (DoubleCoset.doubleCoset a (K : Set G) K).indicator 1 g := by
  have : x * g ∈ DoubleCoset.doubleCoset a (K : Set G) K ↔
      g ∈ DoubleCoset.doubleCoset a (K : Set G) K := by
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨y, hy, z, hz, h⟩
      exact ⟨x⁻¹ * y, K.mul_mem (K.inv_mem hx) hy, z, hz, by
        rw [mul_assoc, mul_assoc, ← mul_assoc y, ← h]; group⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨x * y, K.mul_mem hx hy, z, hz, by group⟩
  by_cases h : g ∈ DoubleCoset.doubleCoset a (K : Set G) K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.mpr h), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.mp h)]

/-- The indicator of `K a K` is right `K`-invariant. -/
theorem doubleCoset_indicator_mul_right (a : G) {x : G} (hx : x ∈ K) (g : G) :
    (DoubleCoset.doubleCoset a (K : Set G) K).indicator (1 : G → k) (g * x) =
      (DoubleCoset.doubleCoset a (K : Set G) K).indicator 1 g := by
  have : g * x ∈ DoubleCoset.doubleCoset a (K : Set G) K ↔
      g ∈ DoubleCoset.doubleCoset a (K : Set G) K := by
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨y, hy, z, hz, h⟩
      exact ⟨y, hy, z * x⁻¹, K.mul_mem hz (K.inv_mem hx), by
        rw [← mul_assoc, ← h]; group⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, hy, z * x, K.mul_mem hz hx, by group⟩
  by_cases h : g ∈ DoubleCoset.doubleCoset a (K : Set G) K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.mpr h), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.mp h)]

/-- The indicator of `K a K` takes only the values `0` and `1`. -/
theorem doubleCoset_indicator_eq_zero_or_one (a : G) (g : G) :
    (DoubleCoset.doubleCoset a (K : Set G) K).indicator (1 : G → k) g = 0 ∨
      (DoubleCoset.doubleCoset a (K : Set G) K).indicator (1 : G → k) g = 1 := by
  by_cases h : g ∈ DoubleCoset.doubleCoset a (K : Set G) K
  · exact Or.inr (by rw [Set.indicator_of_mem h, Pi.one_apply])
  · exact Or.inl (Set.indicator_of_notMem h _)

end HeckeAct

section HeckeGL

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} {F : Type*} [Field F]
  (O : Subring F) (ϖ : Fˣ) (i : ℕ) (ρ : Representation k (GL (Fin n) F) V)

/-- Characterisation: `H_{i,x}` maps `GL_n(O)`-fixed vectors to `GL_n(O)`-fixed vectors. -/
theorem heckeOperatorGL_mem_sphericalVectors
    (v : ρ.sphericalVectors (O.generalLinearGroup (Fin n))) :
    ρ.heckeOperatorGL O ϖ i v ∈ ρ.sphericalVectors (O.generalLinearGroup (Fin n)) :=
  heckeAct_mem_sphericalVectors ρ _ (fun _ hx g => doubleCoset_indicator_mul_left _ _ hx g)
    (fun _ hx g => doubleCoset_indicator_mul_right _ _ hx g) v.2

/-- Characterisation: `H_{i,x}` is additive on `V^{GL_n(O)}`. -/
theorem heckeOperatorGL_add (v w : ρ.sphericalVectors (O.generalLinearGroup (Fin n))) :
    ρ.heckeOperatorGL O ϖ i (v + w) = ρ.heckeOperatorGL O ϖ i v + ρ.heckeOperatorGL O ϖ i w :=
  heckeAct_add ρ _ (doubleCoset_indicator_eq_zero_or_one _ _) (v : V) w

/-- Characterisation: `H_{i,x}` is `k`-homogeneous on `V^{GL_n(O)}`. -/
theorem heckeOperatorGL_smul (c : k) (v : ρ.sphericalVectors (O.generalLinearGroup (Fin n))) :
    ρ.heckeOperatorGL O ϖ i (c • v) = c • ρ.heckeOperatorGL O ϖ i v :=
  heckeAct_smul ρ _ (doubleCoset_indicator_eq_zero_or_one _ _) c (v : V)

/-- Characterisation: `H_{i,x}` is a `k`-linear endomorphism of `V^{GL_n(O)}`. -/
theorem exists_linearMap_heckeOperatorGL :
    ∃ T : ρ.sphericalVectors (O.generalLinearGroup (Fin n)) →ₗ[k]
        ρ.sphericalVectors (O.generalLinearGroup (Fin n)),
      ∀ v, (T v : V) = ρ.heckeOperatorGL O ϖ i v :=
  ⟨{ toFun := fun v => ⟨_, heckeOperatorGL_mem_sphericalVectors O ϖ i ρ v⟩
     map_add' := fun v w => Subtype.ext (heckeOperatorGL_add O ϖ i ρ v w)
     map_smul' := fun c v => Subtype.ext (heckeOperatorGL_smul O ϖ i ρ c v) }, fun _ => rfl⟩

/-- Characterisation: `H_{i,p}` is a `k`-linear endomorphism of `V^{GL₂(ℤ_p)}`. -/
theorem exists_linearMap_heckeOperatorGL2 (p : ℕ) [Fact p.Prime]
    (ρ : Representation k (GL (Fin 2) ℚ_[p]) V) :
    ∃ T : ρ.sphericalVectors ((PadicInt.subring p).generalLinearGroup (Fin 2)) →ₗ[k]
        ρ.sphericalVectors ((PadicInt.subring p).generalLinearGroup (Fin 2)),
      ∀ v, (T v : V) = ρ.heckeOperatorGL2 p i v :=
  exists_linearMap_heckeOperatorGL _ _ i ρ

/-- `1` is a spherical vector of the trivial representation on `ℚ`. -/
theorem one_mem_sphericalVectors_trivial {G : Type*} [Group G] (K : Subgroup G) :
    (1 : ℚ) ∈ (trivial ℚ G ℚ).sphericalVectors K := by
  rw [sphericalVectors, mem_invariants]
  intro x
  simp

/-- The swap matrix `[[0, 1], [1, 0]]`. -/
def swapGL2 (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two],
    by simp [one_fin_two]⟩

/-- The swap matrix lies in `GL₂(ℤ_p)`. -/
theorem swapGL2_mem (p : ℕ) [Fact p.Prime] :
    swapGL2 ℚ_[p] ∈ (PadicInt.subring p).generalLinearGroup (Fin 2) := by
  rw [Subring.mem_generalLinearGroup_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
  · change !![(0 : ℚ_[p]), 1; 1, 0] i j ∈ _
    fin_cases i <;> fin_cases j <;> simp [zero_mem, one_mem]

/-- Non-central double coset: `H_{1,p}` on the trivial representation of `GL₂(ℚ_p)` on `ℚ`
does not send `1` to `1` (the source's value is `p + 1`). `GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)`
contains the two left cosets of `diag(p, 1)` and `diag(1, p)`, so `H_{1,p}` is not the single
translate `ρ(diag(p, 1))`. -/
theorem heckeOperatorGL2_one_trivial_ne_one (p : ℕ) [Fact p.Prime] :
    (trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ).heckeOperatorGL2 p 1
      ⟨1, one_mem_sphericalVectors_trivial _⟩ ≠ 1 := by
  set K := (PadicInt.subring p).generalLinearGroup (Fin 2)
  set ϖ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  set a := GeneralLinearGroup.fundamentalCocharacter ℚ_[p] 2 1 ϖ
  set w := swapGL2 ℚ_[p]
  set f := (DoubleCoset.doubleCoset a (K : Set (GL (Fin 2) ℚ_[p])) K).indicator
    (1 : GL (Fin 2) ℚ_[p] → ℚ)
  have hw : w ∈ K := swapGL2_mem p
  change (trivial ℚ _ ℚ).heckeAct K f 1 ≠ 1
  set T := {y : GL (Fin 2) ℚ_[p] ⧸ K | f y.out ≠ 0}
  have hmem : ∀ g ∈ DoubleCoset.doubleCoset a (K : Set (GL (Fin 2) ℚ_[p])) K,
      ((g : GL (Fin 2) ℚ_[p] ⧸ K) ∈ T) := by
    intro g hg
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K g
    change f _ ≠ 0
    rw [hc]
    change (DoubleCoset.doubleCoset a (K : Set (GL (Fin 2) ℚ_[p])) K).indicator 1 (g * c) ≠ 0
    rw [doubleCoset_indicator_mul_right K a c.2, Set.indicator_of_mem hg]
    exact one_ne_zero
  have h1 : ((a : GL (Fin 2) ℚ_[p] ⧸ K)) ∈ T :=
    hmem a (DoubleCoset.mem_doubleCoset.mpr ⟨1, K.one_mem, 1, K.one_mem, by group⟩)
  have h2 : ((w * a * w : GL (Fin 2) ℚ_[p]) : GL (Fin 2) ℚ_[p] ⧸ K) ∈ T :=
    hmem _ (DoubleCoset.mem_doubleCoset.mpr ⟨w, hw, w, hw, rfl⟩)
  have hne : ((a : GL (Fin 2) ℚ_[p] ⧸ K)) ≠ ((w * a * w : GL (Fin 2) ℚ_[p]) : _ ⧸ K) := by
    rw [Ne, QuotientGroup.eq, Subring.mem_generalLinearGroup_iff]
    rintro ⟨h, -⟩
    have h00 := h 0 0
    have ha : ((a⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        !![(p : ℚ_[p])⁻¹, 0; 0, 1] := by
      rw [← map_inv, coe_fundamentalCocharacter_two_one]
      simp [ϖ]
    have ha' : ((a : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        !![(p : ℚ_[p]), 0; 0, 1] := by
      rw [coe_fundamentalCocharacter_two_one]
      simp [ϖ]
    have hw' : ((w : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![0, 1; 1, 0] := rfl
    rw [Units.val_mul, Units.val_mul, Units.val_mul, ha, ha', hw'] at h00
    simp at h00
    exact (not_le.mpr (Fact.out : p.Prime).one_lt) (by exact_mod_cast h00)
  have hf01 : ∀ g, f g = 0 ∨ f g = 1 := doubleCoset_indicator_eq_zero_or_one K a
  by_cases hT : T.Finite
  · rw [heckeAct_eq_sum _ K hT (fun y hy => hy)]
    have hsum : ∑ y ∈ hT.toFinset, f y.out • (trivial ℚ _ ℚ) y.out 1 =
        (hT.toFinset.card : ℚ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Set.Finite.mem_toFinset] at hy
      rcases hf01 y.out with h | h
      · exact absurd h hy
      · rw [h, trivial_apply, one_smul]
    rw [hsum]
    have hcard : 1 < hT.toFinset.card :=
      Finset.one_lt_card.mpr ⟨_, (Set.Finite.mem_toFinset hT).mpr h1, _,
        (Set.Finite.mem_toFinset hT).mpr h2, hne⟩
    exact_mod_cast hcard.ne'
  · rw [heckeAct_eq_zero_of_infinite _ K hf01 hT]
    exact zero_ne_one

end HeckeGL

variable {k G V V' : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- `f_u` is right `K`-invariant when `v` is `K`-fixed: the embedding lands in functions on
`G/K`. -/
theorem matrixCoefficient_mul_right (ρ' : Representation k G V') (B : V →ₗ[k] V' →ₗ[k] k)
    {K : Subgroup G} {v : V'} (hv : v ∈ ρ'.sphericalVectors K) (u : V) (g : G) {x : G}
    (hx : x ∈ K) : ρ'.matrixCoefficient B v u (g * x) = ρ'.matrixCoefficient B v u g := by
  have hvx : ρ' x v = v := (mem_invariants _ v).mp hv ⟨x, hx⟩
  simp only [matrixCoefficient, LinearMap.pi_apply, LinearMap.flip_apply, map_mul,
    Module.End.mul_apply, hvx]

/-- For an invariant pairing, `u ↦ f_u` is `G`-equivariant for left translation:
`f_{π(h)u}(g) = f_u(h⁻¹ g)`. -/
theorem matrixCoefficient_apply_translate (ρ : Representation k G V)
    (ρ' : Representation k G V') (B : V →ₗ[k] V' →ₗ[k] k)
    (hB : ∀ h u w, B (ρ h u) (ρ' h w) = B u w) (v : V') (u : V) (h g : G) :
    ρ'.matrixCoefficient B v (ρ h u) g = ρ'.matrixCoefficient B v u (h⁻¹ * g) := by
  simp only [matrixCoefficient, LinearMap.pi_apply, LinearMap.flip_apply]
  have : ρ' g v = ρ' h (ρ' (h⁻¹ * g) v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [this, hB]

/-- Agreement: `f_u(g) = B(u, ρ'(g) v)` is `Representation.matrixCoeff ρ' (B u) v`
(`Canon.RepresentationTheory.Compact.PeterWeyl`), the coefficient `⟨v*, ρ'(g) v⟩` at
`v* = B u`. -/
theorem matrixCoefficient_eq_matrixCoeff (ρ' : Representation k G V')
    (B : V →ₗ[k] V' →ₗ[k] k) (v : V') (u : V) :
    ρ'.matrixCoefficient B v u = ρ'.matrixCoeff (B u) v :=
  rfl

/-- A property of `C(G(F)/K₀)` in its non-Satake form, for `G ⧸ K` finite and `G` discrete:
if `ȟ ⋆ v = χ(h) v` (`ȟ(z) = h(z⁻¹)`) for the `K`-fixed vector `v`, every matrix coefficient
`f_u` lies in `K.heckeEigenfunctions χ`. -/
theorem matrixCoefficient_mem_heckeEigenfunctions [TopologicalSpace G] [DiscreteTopology G]
    (K : Subgroup G) [Finite (G ⧸ K)] (ρ' : Representation k G V')
    (B : V →ₗ[k] V' →ₗ[k] k)
    {v : V'} (hv : v ∈ ρ'.sphericalVectors K) (χ : (G → k) → k)
    (hχ : ∀ h ∈ K.heckeAlgebra k, ρ'.heckeAct K (fun z => h z⁻¹) v = χ h • v) (u : V) :
    ρ'.matrixCoefficient B v u ∈ K.heckeEigenfunctions χ := by
  have hvK : ∀ x ∈ K, ρ' x v = v := fun x hx => (mem_invariants _ v).mp hv ⟨x, hx⟩
  refine ⟨IsLocallyConstant.of_discrete _, fun x hx g => ?_, fun h hh => funext fun x => ?_⟩
  · simp only [matrixCoefficient, LinearMap.pi_apply, LinearMap.flip_apply, map_mul,
      Module.End.mul_apply, hvK x hx]
  · simp only [Subgroup.heckeConv, matrixCoefficient, LinearMap.pi_apply,
      LinearMap.flip_apply, Pi.smul_apply, smul_eq_mul]
    have hR : χ h * B u (ρ' x v) =
        ∑ᶠ z : G ⧸ K, B u (ρ' (x * z.out) v) * h z.out⁻¹ := by
      have e : χ h * B u (ρ' x v) = B u (ρ' x (χ h • v)) := by
        rw [map_smul, map_smul, smul_eq_mul]
      rw [e, ← hχ h hh, heckeAct, map_finsum _ (Set.toFinite _), map_finsum _ (Set.toFinite _)]
      refine finsum_congr fun z => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← Module.End.mul_apply, ← map_mul]
    rw [hR, ← finsum_comp_equiv (MulAction.toPerm x : Equiv.Perm (G ⧸ K))]
    refine finsum_congr fun z => ?_
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (x * z.out)
    have hz : (MulAction.toPerm x : Equiv.Perm (G ⧸ K)) z = ((x * z.out : G) : G ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' z]
      rfl
    rw [hz, hc, map_mul, Module.End.mul_apply, hvK c c.2]
    congr 1
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
      hh.1 _ (inv_mem c.2)]

end Representation

namespace Subgroup

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

/-- Degenerate case `K = G`: `H(G, G)` is the constants, its character is `f ↦ f(1)`, and the
spherical function is the constant `1`. -/
theorem isSphericalFunction_top_one :
    (⊤ : Subgroup G).IsSphericalFunction (fun f => f 1) (1 : G → R) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun f hf => funext fun x => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, f = fun _ => c := ⟨f 1, funext (eq_of_mem_heckeAlgebra_top hf)⟩
  simp only [heckeConv]
  rw [finsum_quotient_top]
  simp

/-- Orientation: under `Subgroup.heckeConv`, `(f ∗ S)(1) = χ(f) S(1)` reads
`Σ_{yK} f(y) S(y⁻¹) = χ(f)`, the form the source's (6.3) `∫_G f S = χ(f)` takes here. -/
theorem IsSphericalFunction.finsum_mul_inv {K : Subgroup G} {χ : (G → R) → R} {S : G → R}
    (h : K.IsSphericalFunction χ S) {f : G → R} (hf : f ∈ K.heckeAlgebra R) :
    ∑ᶠ y : G ⧸ K, f y.out * S y.out⁻¹ = χ f := by
  simpa [heckeConv, h.2.2.1] using congrFun (h.2.2.2 f hf) 1

/-- Non-instance: the constant `1` is spherical for `f ↦ f(1)` but not for `f ↦ 2 f(1)` (the
eigen-equation fails at `f = 1`). -/
theorem not_isSphericalFunction_top_two :
    ¬ (⊤ : Subgroup G).IsSphericalFunction (fun f => 2 * f 1) (1 : G → ℚ) := by
  rintro ⟨-, -, -, h⟩
  have := congrFun (h _ (const_mem_heckeAlgebra_top (1 : ℚ))) 1
  simp only [heckeConv] at this
  rw [finsum_quotient_top] at this
  norm_num at this

/-- Non-instance: the zero function is never spherical (normalisation `S(1) = 1`). -/
theorem not_isSphericalFunction_zero [Nontrivial R] (K : Subgroup G) (χ : (G → R) → R) :
    ¬ K.IsSphericalFunction χ 0 :=
  fun h => zero_ne_one (α := R) h.2.2.1

/-- Degenerate case `K = G`: the constant `1` lies in the eigenspace of `f ↦ f(1)`. -/
theorem one_mem_heckeEigenfunctions_top [TopologicalSpace G] :
    (1 : G → R) ∈ (⊤ : Subgroup G).heckeEigenfunctions (fun f => f 1) := by
  refine ⟨IsLocallyConstant.const 1, fun _ _ _ => rfl, fun h hh => funext fun x => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, h = fun _ => c := ⟨h 1, funext (eq_of_mem_heckeAlgebra_top hh)⟩
  simp only [heckeConv]
  rw [finsum_quotient_top]
  simp

/-- Non-instance: the eigenvalue is prescribed; the constant `1` (an eigenvector for `f ↦ f(1)`)
is not in the eigenspace of the character `f ↦ 2 f(1)`. -/
theorem one_not_mem_heckeEigenfunctions_top_two [TopologicalSpace G] :
    (1 : G → ℚ) ∉ (⊤ : Subgroup G).heckeEigenfunctions (fun f => 2 * f 1) := by
  rintro ⟨-, -, h⟩
  have := congrFun (h _ (const_mem_heckeAlgebra_top (1 : ℚ))) 1
  simp only [heckeConv] at this
  rw [finsum_quotient_top] at this
  norm_num at this

/-- Non-instance: a function that is not right `K`-invariant is excluded. For `K = G`
nontrivial, the function that is `0` at the representative of the one coset and `1` elsewhere
is not. -/
theorem not_mem_heckeEigenfunctions_top [TopologicalSpace G] [Nontrivial G] [DecidableEq G]
    (χ : (G → ℚ) → ℚ) :
    (fun g => if g = (1 : G ⧸ (⊤ : Subgroup G)).out then (0 : ℚ) else 1) ∉
      (⊤ : Subgroup G).heckeEigenfunctions χ := by
  rintro ⟨-, h, -⟩
  set a := (1 : G ⧸ (⊤ : Subgroup G)).out
  obtain ⟨b, hb⟩ := exists_ne a
  have := h (a⁻¹ * b) (mem_top _) a
  simp [hb] at this

/-- Degenerate case `K = G`, `N = 1`: the constant `1` is the Whittaker function of
`f ↦ f(1)`. -/
theorem isWhittakerFunction_top_bot :
    (⊤ : Subgroup G).IsWhittakerFunction ⊥ (1 : (⊥ : Subgroup G) →* Rˣ) (fun f => f 1)
      (1 : G → R) := by
  refine ⟨fun _ _ _ => rfl, rfl, fun n g => by simp, fun f hf => funext fun x => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, f = fun _ => c := ⟨f 1, funext (eq_of_mem_heckeAlgebra_top hf)⟩
  simp only [heckeConv]
  rw [finsum_quotient_top]
  simp

/-- Non-instance: the Hecke eigen-equation is checked; the constant `1` is not a Whittaker
function for `f ↦ 2 f(1)`. -/
theorem not_isWhittakerFunction_top_bot_two :
    ¬ (⊤ : Subgroup G).IsWhittakerFunction ⊥ (1 : (⊥ : Subgroup G) →* ℚˣ)
      (fun f => 2 * f 1) (1 : G → ℚ) := by
  rintro ⟨-, -, -, h⟩
  have := congrFun (h _ (const_mem_heckeAlgebra_top (1 : ℚ))) 1
  simp only [heckeConv] at this
  rw [finsum_quotient_top] at this
  norm_num at this

/-- The character `n ↦ 2ⁿ` of `N = ℤ`. -/
noncomputable def psiTwo : (⊤ : Subgroup (Multiplicative ℤ)) →* ℚˣ :=
  (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp (⊤ : Subgroup (Multiplicative ℤ)).subtype

/-- Non-instance: `W(n) = 2ⁿ` is `(N, Ψ)`-equivariant for `Ψ(n) = 2ⁿ`, not
`(N, Ψ⁻¹)`-equivariant, so it is not a Whittaker function for `Ψ`, whatever the Hecke
character. -/
theorem not_isWhittakerFunction_powTwo (χ : (Multiplicative ℤ → ℚ) → ℚ) :
    ¬ (⊥ : Subgroup (Multiplicative ℤ)).IsWhittakerFunction ⊤ psiTwo χ
      (fun g => (2 : ℚ) ^ g.toAdd) := by
  rintro ⟨-, -, h, -⟩
  have := h ⟨Multiplicative.ofAdd 1, mem_top _⟩ 1
  norm_num [psiTwo] at this

/-- Degenerate case `K = G`, one-point `T`: the Dirac mass at the character `f ↦ f(1)` is the
Plancherel measure (`∫_G f₁ conj f₂ = f₁(1) conj f₂(1)`). -/
theorem isPlancherelMeasure_top_dirac :
    (⊤ : Subgroup G).IsPlancherelMeasure (fun (_ : Unit) f => f 1) (Measure.dirac ()) := by
  intro f₁ hf₁ f₂ hf₂
  obtain ⟨c₁, rfl⟩ : ∃ c, f₁ = fun _ => c :=
    ⟨f₁ 1, funext (eq_of_mem_heckeAlgebra_top hf₁)⟩
  obtain ⟨c₂, rfl⟩ : ∃ c, f₂ = fun _ => c :=
    ⟨f₂ 1, funext (eq_of_mem_heckeAlgebra_top hf₂)⟩
  rw [finsum_quotient_top]
  simp

/-- Non-instance: for `K = G`, `T = {0, 1}`, `χ₁(f) = 2 f(1)`, `χ₀ = 0`, the measure
`½ δ₁` satisfies the consequence `f(1) = ∫ χ_γ(f) dμ` (formula 6.5) but not the
Plancherel identity (`∫ |χ_γ(1)|² dμ = 2 ≠ 1`). -/
theorem not_isPlancherelMeasure_halfDirac :
    ¬ (⊤ : Subgroup G).IsPlancherelMeasure (fun (b : Bool) f => if b then 2 * f 1 else 0)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
  intro h
  have := h _ (const_mem_heckeAlgebra_top (1 : ℂ)) _ (const_mem_heckeAlgebra_top (1 : ℂ))
  rw [finsum_quotient_top, integral_smul_measure, integral_dirac] at this
  norm_num [Complex.real_smul, map_ofNat] at this

/-- The characters `χ_t(f) = Σ_g f(g) i^{tg}` of `H(ℤ/4, 1)`, `t ∈ ℤ/4`. -/
noncomputable def charZMod4 (t : Fin 4) (f : Multiplicative (ZMod 4) → ℂ) : ℂ :=
  ∑ g : ZMod 4, f (Multiplicative.ofAdd g) * Complex.I ^ ((t : ℕ) * g.val)

/-- Non-degenerate positive case, `G = ℤ/4`, `K = 1` (a finite model of
`GL₁(F)/GL₁(O) = ℤ`): the uniform measure of mass `1` on the four characters is a Plancherel
measure (Parseval). The literal (6.4) without conjugation fails here: `f₁ = δ₁`, `f₂ = δ₃`
give `0` on the left and `¼ Σ_t i^{4t} = 1` on the right. -/
theorem isPlancherelMeasure_zmod4 :
    (⊥ : Subgroup (Multiplicative (ZMod 4))).IsPlancherelMeasure charZMod4
      ((4⁻¹ : ℝ≥0∞) • Measure.count) := by
  open Complex in
  intro f₁ _ f₂ _
  rw [finsum_quotient_bot (F := fun g => f₁ g * starRingEnd ℂ (f₂ g)),
    finsum_eq_sum_of_fintype, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp only [count_real_singleton, one_smul, charZMod4, map_sum, map_mul, map_pow, conj_I,
    Fin.sum_univ_four]
  have e : ∀ F : Multiplicative (ZMod 4) → ℂ, ∑ g, F g =
      F (.ofAdd 0) + F (.ofAdd 1) + F (.ofAdd 2) + F (.ofAdd 3) := fun F => by
    rw [← (Equiv.sum_comp Multiplicative.ofAdd F)]; exact Fin.sum_univ_four _
  have e' : ∀ F : ZMod 4 → ℂ, ∑ g, F g = F 0 + F 1 + F 2 + F 3 := fun F =>
    Fin.sum_univ_four F
  have f0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have f1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have f2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have f3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have i6 : I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring
  have i9 : I ^ 9 = I := by
    rw [show 9 = 4 * 2 + 1 from rfl, pow_succ, pow_mul, I_pow_four]; ring
  simp only [e, e', f0, f1, f2, f3, ZMod.val_zero, h1, h2, h3, Nat.reduceMul, mul_zero,
    pow_zero, mul_one, pow_one, neg_pow I, I_sq, i3, I_pow_four, i6, i9, ENNReal.toReal_inv]
  rw [ENNReal.toReal_ofNat, Complex.real_smul]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

end Subgroup

