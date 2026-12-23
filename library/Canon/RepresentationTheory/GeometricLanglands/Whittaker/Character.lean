import Canon.Algebra.Lie.Loop.Basic
import Canon.RepresentationTheory.GeometricLanglands.KacMoody
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

section Whittaker

variable {k : Type*} [Field k] {n : Type*} [LieRing n] [LieAlgebra k n] {I : Type*} [Fintype I]

/-- The (conductor `0`) affine Whittaker character `ψ : n((t)) → k`: the composite
`n((t)) → n/[n,n]((t)) ≅ ⊕_{i ∈ I} k((t)) → k((t)) → k` of the projection, the coordinates in the
basis `b` of `n/[n,n]` given by the simple root vectors, the sum over `I` and the residue
`f ↦ Res_{t=0} f dt` (the coefficient of `t⁻¹`). Also Frenkel's `χ` of the Drinfeld–Sokolov
reduction, `(x_i(t))_i ↦ ∑_i Res_{t=0} x_i(t) dt`.
Any basis `b` of `n/[n,n]` is admitted: that `b` consists of the images of the simple root vectors
is the caller's reading, not a hypothesis. For `n` the nilradical of a `PrincipalNilpotentDatum` in
characteristic `0` and `b i` the image of `e_i`, it is the datum's
`PrincipalNilpotentDatum.affineWhittakerCharacter`, the restriction of `whittakerFunctional`.
See more: Raskin, *W-algebras and Whittaker categories*, §1.7, unnumbered (p. 4).
See more: Frenkel, *Langlands correspondence for loop groups*, §8.3.2, prose (p. 247).
Catalogue: rt-def-affine-whittaker-character. -/
def affineWhittakerCharacter (b : Module.Basis I k (n ⧸ (derivedSeries k n 1).toSubmodule)) :
    LaurentSeries k ⊗[k] n →ₗ[k] k :=
  TensorProduct.lift <|
    (LinearMap.mul k k).compl₂ ((∑ i, b.coord i) ∘ₗ (derivedSeries k n 1).toSubmodule.mkQ) ∘ₗ
      HahnSeries.coeff.linearMap (-1)

/-- `ψ(f ⊗ x) = Res_{t=0}(f dt) · ∑_i b.coord i (x̄)`.
See more: Raskin, *W-algebras and Whittaker categories*, §1.7, unnumbered (p. 4).
Catalogue: rt-def-affine-whittaker-character. -/
@[simp]
lemma affineWhittakerCharacter_tmul
    (b : Module.Basis I k (n ⧸ (derivedSeries k n 1).toSubmodule)) (f : LaurentSeries k) (x : n) :
    affineWhittakerCharacter b (f ⊗ₜ x) =
      f.coeff (-1) * (∑ i, b.coord i) (Submodule.Quotient.mk x) :=
  rfl

/-- Frenkel's character `χ` of `n((t))` of the Drinfeld–Sokolov reduction, as a factorization
character: the affine Whittaker character vanishes on `[n((t)), n((t))]` (it spans a one-point
coadjoint `N((t))`-orbit) and on `n[[t]]` (conductor `0`).
See more: Frenkel, *Langlands correspondence for loop groups*, §8.3.2, prose (p. 247).
Catalogue: rt-def-character-n-used-drinfeld-sokolov-reduction. -/
def affineWhittakerLoopCharacter
    (b : Module.Basis I k (n ⧸ (derivedSeries k n 1).toSubmodule)) : LoopCharacter k n where
  toLinearMap := affineWhittakerCharacter b
  map_lie f g x y := by
    have h : (Submodule.Quotient.mk ⁅x, y⁆ : n ⧸ (derivedSeries k n 1).toSubmodule) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
    show (f * g).coeff (-1) * (∑ i, b.coord i) (Submodule.Quotient.mk ⁅x, y⁆) = 0
    rw [h, map_zero, mul_zero]
  map_arc f x := by
    show (f : LaurentSeries k).coeff (-1) * (∑ i, b.coord i) (Submodule.Quotient.mk x) = 0
    rw [PowerSeries.coeff_coe, if_pos (by norm_num), zero_mul]

end Whittaker

variable (k : Type*) [Field k] (g : Type*) [LieRing g] [LieAlgebra k g] (I : Type*) [Fintype I]
  [DecidableEq I]

/-- The datum fixing the principal nilpotent: a nondegenerate symmetric invariant form `κ` on `𝔤`
(the identification `𝔤 ≅ 𝔤^∨`), a Cartan subalgebra `𝔥` splitting `𝔤` into root spaces, the simple
roots `α_i : 𝔥 → k` (linearly independent, and every root of `(𝔤, 𝔥)` is a non-negative or
non-positive integer combination of them), simple root vectors `e_i ∈ 𝔤_{α_i}` and nonzero vectors
`f_i ∈ 𝔤_{-α_i}` of weight `-α_i`, normalised by `κ(e_i, f_j) = δ_ij`.
See more: Raskin, *W-algebras and Whittaker categories*, §3.2, unnumbered (p. 25).
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
structure PrincipalNilpotentDatum where
  /-- The invariant form `κ`. -/
  form : LinearMap.BilinForm k g
  lieInvariant : form.lieInvariant g
  nondegenerate : form.Nondegenerate
  isSymm : form.IsSymm
  /-- The Cartan subalgebra `𝔥`. -/
  cartan : LieSubalgebra k g
  [isCartanSubalgebra : cartan.IsCartanSubalgebra]
  /-- `𝔥` splits `𝔤`: `𝔤` is the sum of the root spaces `𝔤_χ`. -/
  iSup_rootSpace_eq_top : ⨆ χ : cartan → k, rootSpace cartan χ = ⊤
  /-- The simple roots `α_i : 𝔥 → k`. -/
  simpleRoot : I → cartan → k
  linearIndependent_simpleRoot : LinearIndependent k simpleRoot
  /-- The `α_i` form a base: every root is `±∑_i c_i α_i` with `c_i ∈ ℕ`. -/
  exists_eq_sum_simpleRoot (χ : cartan → k) (hχ : rootSpace cartan χ ≠ ⊥) :
    ∃ c : I → ℕ, χ = ∑ i, c i • simpleRoot i ∨ χ = -∑ i, c i • simpleRoot i
  /-- The simple root vectors `e_i`. -/
  e : I → g
  /-- The vectors `f_i` of weight `-α_i`. -/
  f : I → g
  e_mem_rootSpace (i : I) : e i ∈ rootSpace cartan (simpleRoot i)
  f_mem_rootSpace (i : I) : f i ∈ rootSpace cartan (-simpleRoot i)
  f_ne_zero (i : I) : f i ≠ 0
  form_e_f (i j : I) : form (e i) (f j) = if i = j then 1 else 0

attribute [instance] PrincipalNilpotentDatum.isCartanSubalgebra

variable {k g I}

/-- The residue pairing `⟨f ⊗ x, h ⊗ y⟩ = Res_{t=0}(f h dt) · κ(x, y)` on `𝔤((t))`, which identifies
`𝔤((t))^∨` with `𝔤((t)) dt`.
See more: Raskin, *W-algebras and Whittaker categories*, §3.2, unnumbered (p. 25).
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
def residuePairing (κ : LinearMap.BilinForm k g) :
    LaurentSeries k ⊗[k] g →ₗ[k] LaurentSeries k ⊗[k] g →ₗ[k] k :=
  TensorProduct.curry <|
    TensorProduct.lift ((LinearMap.mul k k) ∘ₗ HahnSeries.coeff.linearMap (-1)) ∘ₗ
      TensorProduct.map (LinearMap.mul' k (LaurentSeries k)) (TensorProduct.lift κ) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k (LaurentSeries k) g (LaurentSeries k) g).toLinearMap

namespace PrincipalNilpotentDatum

/-- The principal nilpotent element `f = ∑_{i ∈ I} f_i`.
See more: Raskin, *W-algebras and Whittaker categories*, §3.2, unnumbered (p. 25).
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
def principalNilpotent (D : PrincipalNilpotentDatum k g I) : g := ∑ i, D.f i

/-- The functional `X ↦ Res_{t=0} κ(f, X) dt` on `𝔤((t))`: the image of `f dt` under
`𝔤((t)) dt ≅ 𝔤((t))^∨`, whose restrictions are the Whittaker characters `ψ°_{I_n}`.
See more: Raskin, *W-algebras and Whittaker categories*, §3.2, unnumbered (p. 25).
Catalogue: rt-con-principal-nilpotent-element-f-realizing-whittaker-character-. -/
def whittakerFunctional (D : PrincipalNilpotentDatum k g I) : LaurentSeries k ⊗[k] g →ₗ[k] k :=
  residuePairing D.form (1 ⊗ₜ D.principalNilpotent)

/-- The Lie subalgebra of `𝔤` generated by the `e_i`, playing the role of the nilradical `n`.
Raskin §1.2 (p. 2) works with a reductive `𝔤` in characteristic 0; neither hypothesis is
imposed here, so this is more general than the source.
See more: Raskin, §1.2 (p. 2). Here: the subalgebra the `e_i` generate; agreement with the
source's definition is not proved. -/
def nilradical (D : PrincipalNilpotentDatum k g I) : LieSubalgebra k g :=
  LieSubalgebra.lieSpan k g (Set.range D.e)

/-- The affine Whittaker character of the datum, `ψ(X) = Res_{t=0} κ(f, X) dt` on `n((t))`: the
restriction of `whittakerFunctional` to `n((t))`, `n` the nilradical generated by the `e_i`. Its
simple root vectors are those of the datum; the basis form `LieAlgebra.affineWhittakerCharacter`
takes a basis of `n/[n,n]` from the caller instead.
See more: Raskin, *W-algebras and Whittaker categories*, §1.7, unnumbered (p. 4).
Catalogue: rt-def-affine-whittaker-character. -/
def affineWhittakerCharacter (D : PrincipalNilpotentDatum k g I) :
    LaurentSeries k ⊗[k] D.nilradical →ₗ[k] k :=
  D.whittakerFunctional ∘ₗ TensorProduct.map LinearMap.id D.nilradical.incl.toLinearMap

/-- Frenkel's character `χ` of `n((t))` read off the datum, as a factorization character: in
characteristic `0` the restricted functional vanishes on `[n((t)), n((t))]`, since `[n, n]` lies in
the sum of the root spaces of height at least two, which `κ` pairs to zero with every `f_j`;
and on `n[[t]]` (conductor `0`).
See more: Frenkel, *Langlands correspondence for loop groups*, §8.3.2, prose (p. 247).
Catalogue: rt-def-character-n-used-drinfeld-sokolov-reduction. -/
def affineWhittakerLoopCharacter [CharZero k] (D : PrincipalNilpotentDatum k g I) :
    LoopCharacter k D.nilradical where
  toLinearMap := D.affineWhittakerCharacter
  map_lie f f' x y := by
    let H := D.cartan
    let U : ℕ → Submodule k g := fun m =>
      ⨆ c : {c : I → ℕ // m ≤ ∑ i, c i},
        (rootSpace H (∑ i, c.1 i • D.simpleRoot i)).toSubmodule
    have hortho : ∀ (χ ψ : H → k) (u v : g), u ∈ rootSpace H χ → v ∈ rootSpace H ψ →
        χ + ψ ≠ 0 → D.form u v = 0 := by
      intro χ ψ u v hu hv hχψ
      obtain ⟨h, hh⟩ : ∃ h, χ h + ψ h ≠ 0 := by
        by_contra! hc
        exact hχψ (funext hc)
      obtain ⟨a, ha⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hu h
      obtain ⟨b, hb⟩ := (LieModule.mem_genWeightSpace _ _ _).1 hv h
      have key (u v : g) :
          D.form ((LieModule.toEnd k H g h - χ h • (1 : Module.End k g)) u) v +
            D.form u ((LieModule.toEnd k H g h - ψ h • (1 : Module.End k g)) v) =
              -(χ h + ψ h) * D.form u v := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, LieModule.toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module,
          smul_eq_mul]
        rw [D.lieInvariant]
        ring
      have hind : ∀ n a b (u v : g), a + b ≤ n →
          ((LieModule.toEnd k H g h - χ h • (1 : Module.End k g)) ^ a) u = 0 →
          ((LieModule.toEnd k H g h - ψ h • (1 : Module.End k g)) ^ b) v = 0 →
            D.form u v = 0 := by
        intro n
        induction n with
        | zero =>
          intro a b u v hab hu _
          obtain rfl : a = 0 := by omega
          rw [pow_zero, Module.End.one_apply] at hu
          rw [hu, map_zero, LinearMap.zero_apply]
        | succ n ih =>
          intro a b u v hab hu hv
          rcases a with _ | a
          · rw [pow_zero, Module.End.one_apply] at hu
            rw [hu, map_zero, LinearMap.zero_apply]
          rcases b with _ | b
          · rw [pow_zero, Module.End.one_apply] at hv
            rw [hv, map_zero]
          have hu' := hu
          have hv' := hv
          rw [pow_succ, Module.End.mul_apply] at hu' hv'
          have h1 := ih a (b + 1) _ v (by omega) hu' hv
          have h2 := ih (a + 1) b u _ (by omega) hu hv'
          have h3 := key u v
          rw [h1, h2, add_zero, eq_comm, mul_eq_zero] at h3
          exact h3.resolve_left (neg_ne_zero.2 hh)
      exact hind _ a b u v le_rfl ha hb
    have hlie : ∀ a b (u v : g), u ∈ U a → v ∈ U b → ⁅u, v⁆ ∈ U (a + b) := by
      intro a b u v hu hv
      refine Submodule.iSup_induction (motive := fun u => ⁅u, v⁆ ∈ U (a + b)) _ hu ?_ ?_ ?_
      · intro c u hu'
        refine Submodule.iSup_induction (motive := fun v => ⁅u, v⁆ ∈ U (a + b)) _ hv ?_ ?_ ?_
        · intro d v hv'
          have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hu' hv'
          have hs : (∑ i, c.1 i • D.simpleRoot i) + ∑ i, d.1 i • D.simpleRoot i =
              ∑ i, (c.1 + d.1) i • D.simpleRoot i := by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          rw [hs] at hm
          refine Submodule.mem_iSup_of_mem ⟨c.1 + d.1, ?_⟩ hm
          have hc := c.2
          have hd := d.2
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          omega
        · rw [lie_zero]
          exact zero_mem _
        · intro v w hv hw
          rw [lie_add]
          exact add_mem hv hw
      · rw [zero_lie]
        exact zero_mem _
      · intro u w hu hw
        rw [add_lie]
        exact add_mem hu hw
    have hanti : U 2 ≤ U 1 :=
      iSup_le fun c => le_iSup_of_le ⟨c.1, le_trans (by norm_num) c.2⟩ le_rfl
    have he (i : I) : D.e i ∈ U 1 := by
      have hs : ∑ j, (Pi.single i 1 : I → ℕ) j • D.simpleRoot j = D.simpleRoot i := by
        rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul],
          Pi.single_eq_same, one_smul]
      refine Submodule.mem_iSup_of_mem ⟨Pi.single i 1, by simp⟩ ?_
      rw [LieSubmodule.mem_toSubmodule, hs]
      exact D.e_mem_rootSpace i
    let N : LieSubalgebra k g :=
      { U 1 with lie_mem' := fun hu hv => hanti (hlie 1 1 _ _ hu hv) }
    have hn (u : g) (hu : u ∈ D.nilradical) : u ∈ U 1 :=
      (LieSubalgebra.lieSpan_le (K := N)).2 (by rintro _ ⟨i, rfl⟩; exact he i) hu
    have hf (j : I) (v : g) (hv : v ∈ U 2) : D.form (D.f j) v = 0 := by
      refine Submodule.iSup_induction (motive := fun v => D.form (D.f j) v = 0) _ hv ?_
        (map_zero _) fun v w hv hw => by rw [map_add, hv, hw, add_zero]
      intro c v hv'
      refine hortho _ _ _ _ (D.f_mem_rootSpace j) hv' fun h => ?_
      have hsum : ∑ i, c.1 i • D.simpleRoot i = D.simpleRoot j := by
        rw [← sub_eq_zero, sub_eq_neg_add]
        exact h
      have hli := Fintype.linearIndependent_iff.1 D.linearIndependent_simpleRoot
        (fun i => (c.1 i : k) - if i = j then 1 else 0) (by
          simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_smul_eq_nsmul]
          rw [hsum, sub_self])
      have hc (i : I) : c.1 i = if i = j then 1 else 0 := by
        have h' := sub_eq_zero.1 (hli i)
        split_ifs at h' ⊢ <;> exact_mod_cast h'
      have h2 := c.2
      rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        at h2
      omega
    have hxy := hlie 1 1 _ _ (hn x x.2) (hn y y.2)
    show (1 * (f * f')).coeff (-1) * D.form D.principalNilpotent ⁅(x : g), (y : g)⁆ = 0
    rw [principalNilpotent, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_zero fun j _ => hf j _ hxy, mul_zero]
  map_arc f x := by
    show (1 * (f : LaurentSeries k)).coeff (-1) * D.form D.principalNilpotent (x : g) = 0
    rw [one_mul, PowerSeries.coeff_coe, if_pos (by norm_num), zero_mul]

end PrincipalNilpotentDatum

namespace LoopCharacter

variable {n : Type*} [LieRing n] [LieAlgebra k n] (χ : LoopCharacter k n)

/-- The character module `k_χ`: the line `k` on which `x ∈ n((t))` acts by `χ(x)`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §2.3.2 (p. 29).
Catalogue: rt-def-character-module-k-factorization-algebra. -/
def CharacterModule (_ : LoopCharacter k n) : Type _ := k

/-- `k_χ` is the additive group of `k`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §2.3.2 (p. 29).
Catalogue: rt-def-character-module-k-factorization-algebra. -/
instance : AddCommGroup χ.CharacterModule := inferInstanceAs (AddCommGroup k)

/-- `k_χ` is the `k`-line `k`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §2.3.2 (p. 29).
Catalogue: rt-def-character-module-k-factorization-algebra. -/
instance : Module k χ.CharacterModule := inferInstanceAs (Module k k)

/-- The action `⁅x, a⁆ = χ(x) a` of `n((t))` on `k_χ`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §2.3.2 (p. 29).
Catalogue: rt-def-character-module-k-factorization-algebra. -/
instance : LieRingModule (LaurentSeries k ⊗[k] n) χ.CharacterModule where
  bracket x a := χ.toLinearMap x • a
  add_lie x y a := by simp only [map_add, add_smul]
  lie_add x a b := smul_add _ _ _
  leibniz_lie x y a := by
    have hB : (LieModule.toEnd k (LaurentSeries k ⊗[k] n) _).toLinearMap.compr₂ χ.toLinearMap = 0 :=
      TensorProduct.ext' fun f u => TensorProduct.ext' fun g v => χ.map_lie f g u v
    have h (x y : LaurentSeries k ⊗[k] n) : χ.toLinearMap ⁅x, y⁆ = 0 := LinearMap.congr_fun₂ hB x y
    change _ = χ.toLinearMap ⁅x, y⁆ • a + _
    rw [h, zero_smul, zero_add, smul_comm]

/-- `k_χ` is a Lie module of `n((t))` over `k`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §2.3.2 (p. 29).
Catalogue: rt-def-character-module-k-factorization-algebra. -/
instance : LieModule k (LaurentSeries k ⊗[k] n) χ.CharacterModule where
  smul_lie t x a := by
    change χ.toLinearMap (t • x) • a = t • (χ.toLinearMap x • a)
    rw [map_smul, smul_assoc]
  lie_smul t x a := smul_comm _ _ _

end LoopCharacter

end LieAlgebra

namespace LieHom

variable {k : Type*} [Field k] {P G V : Type*} [LieRing P] [LieAlgebra k P] [LieRing G]
  [LieAlgebra k G] [AddCommGroup V] [Module k V]

/-- See more: Ginzburg, *Perverse sheaves on a loop group and Langlands duality*, §4.3, formula (4.3.1).
Catalogue: rt-con-nilpotent-homomorphism-prim-g. -/
def tannakianLift (ρ : G →ₗ⁅k⁆ Module.End k V) (hρ : Function.Injective ρ)
    (σ : P →ₗ⁅k⁆ Module.End k V) (hσ : ∀ x, σ x ∈ ρ.range) : P →ₗ⁅k⁆ G :=
  (LieEquiv.ofInjective ρ hρ).symm.toLieHom.comp
    { toFun := fun x => ⟨σ x, hσ x⟩
      map_add' := fun x y => Subtype.ext (σ.map_add x y)
      map_smul' := fun t x => Subtype.ext (σ.map_smul t x)
      map_lie' := fun {x y} => Subtype.ext (σ.map_lie x y) }

end LieHom
