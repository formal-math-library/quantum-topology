/-
Tests for the multiplicities in Weyl filtrations.
-/
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.Tilting.Character.WeylFiltration
import Canon.Lemmas.Tilting.General.WeylNontrivial
import Canon.Published3.QuantumGroup.WeylMultiplicity
import Mathlib.Tactic

/-!
# Tests for the multiplicities in Weyl filtrations

* The formal character of a module is the sum of the Weyl characters of the quotients of a Weyl
  filtration. So the multiplicities are determined by the character and do not depend on the
  filtration.
* In the filtration of a Weyl module in one step it has the multiplicity one, and the other Weyl
  modules have the multiplicity zero. A repeated term of the chain contributes nothing.
-/

namespace Published3.QuantumGroup.WeylMultiplicitySanity

open _root_.QuantumGroup Tilting

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]

/-- The formal character of the last term of a chain whose quotients are Weyl modules is the sum of
their Weyl characters. -/
theorem character_last_eq_sum (hC : C.IsFiniteType)
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)) :
    ∀ {n : ℕ} (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V)
      (y : Fin n → I → ℤ), F 0 = ⊥ → (∀ j : Fin n, F j.castSucc ≤ F j.succ) →
      (∀ j, C.IsDominant (y j)) →
      (∀ j : Fin n, Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
        ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ (y j))) →
      RestrictedUq.character (Algebra.lsmul k k (F (Fin.last n)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (F (Fin.last n))) =
        ∑ j, C.weylCharacter (y j) := by
  intro n
  induction n with
  | zero =>
    intro F y h0 _ _ _
    have : Subsingleton (F (Fin.last 0)) := by
      rw [show Fin.last 0 = 0 from rfl, h0]
      infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact RestrictedUq.character_eq_zero_of_subsingleton _
  | succ n ih =>
    intro F y h0 hle hy he
    have hi := ih (fun j => F j.castSucc) (fun j => y j.castSucc) h0 (fun j => hle j.castSucc)
      (fun j => hy j.castSucc) fun j => he j.castSucc
    rw [Fin.sum_univ_castSucc, ← hi]
    obtain ⟨e⟩ := he (Fin.last n)
    have hle := hle (Fin.last n)
    rw [Fin.succ_last] at hle e
    have hact : (Algebra.lsmul k k (WeylModule C k ζ (y (Fin.last n))) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) =
        WeylModule.action C k ζ (y (Fin.last n)) := AlgHom.ext fun a => LinearMap.ext fun v => rfl
    rw [← character_weylModule C ζ hC (hy (Fin.last n)), ← hact]
    have hfin : Module.Finite k (F (Fin.last (n + 1))) := finite_submodule _
    have hN' : RestrictedUq.IsTypeOne (Algebra.lsmul k k (F (Fin.last (n + 1))) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) :=
      RestrictedUq.IsTypeOne.of_injective
        (f := (F (Fin.last (n + 1))).subtype.restrictScalars k)
        (fun a => LinearMap.ext fun w => rfl) (F (Fin.last (n + 1))).injective_subtype hV
    refine RestrictedUq.character_eq_add_of_exact _ hN' _ _
      ((Submodule.inclusion hle).restrictScalars k)
      ((e.toLinearMap ∘ₗ ((F (Fin.last n).castSucc).submoduleOf _).mkQ).restrictScalars k)
      (fun a => LinearMap.ext fun w => rfl)
      (fun a => LinearMap.ext fun w => (e.toLinearMap ∘ₗ
        ((F (Fin.last n).castSucc).submoduleOf _).mkQ).map_smul a w)
      (Submodule.inclusion_injective hle) (e.surjective.comp (Submodule.mkQ_surjective _)) ?_
    ext y
    change y ∈ LinearMap.range ((Submodule.inclusion hle).restrictScalars k) ↔
      e (((F (Fin.last n).castSucc).submoduleOf _).mkQ y) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y.1, hy⟩, rfl⟩

omit [AddCommGroup V] [Module k V] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V] in
/-- Weyl modules of different dominant highest weights are not isomorphic. -/
theorem eq_of_equiv (hC : C.IsFiniteType) {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    (e : WeylModule C k ζ x ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ y) :
    x = y := by
  classical
  have h : C.weylCharacter x = C.weylCharacter y := by
    rw [← character_weylModule C ζ hC hx, ← character_weylModule C ζ hC hy]
    exact RestrictedUq.character_eq_of_isRepHom (e.restrictScalars k)
      fun a => LinearMap.ext fun w => e.map_smul a w
  have h1 := hC.weylMultiplicity_weylCharacter hx y
  rw [h, hC.weylMultiplicity_weylCharacter hy y, if_pos rfl] at h1
  by_contra hxy
  rw [if_neg hxy] at h1
  exact one_ne_zero h1

/-- The multiplicity of a Weyl module in a Weyl filtration is that of its character in the character
of the module. -/
theorem weylMultiplicity_eq (hC : C.IsFiniteType)
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    {n : ℕ} {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (hF : IsWeylFiltration C k ζ F) {x : I → ℤ} (hx : C.IsDominant x) :
    (weylMultiplicity F x : ℤ) = C.weylMultiplicity (RestrictedUq.character
      (Algebra.lsmul k k V :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)) x := by
  classical
  obtain ⟨h0, hn, hle, he⟩ := hF
  choose y hy he using he
  have hch := character_last_eq_sum hC hV F y h0 hle hy he
  rw [hn] at hch
  have htop : RestrictedUq.character (Algebra.lsmul k k V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) =
      RestrictedUq.character (Algebra.lsmul k k
        (⊤ : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) :=
    (RestrictedUq.character_eq_of_isRepHom
      ((Submodule.topEquiv (R := RestrictedUq (RootDatum.rootLattice C) k ζ)
        (M := V)).restrictScalars k) fun a => LinearMap.ext fun w => rfl).symm
  have hs : {j : Fin n | Nonempty ((F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ))
      ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ x)} =
      ↑(Finset.univ.filter fun j => y j = x) := by
    ext j
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨e⟩
      obtain ⟨e'⟩ := he j
      exact ⟨Finset.mem_univ _, eq_of_equiv hC (hy j) hx (e'.symm.trans e)⟩
    · rintro ⟨-, rfl⟩
      exact he j
  rw [htop, hch, C.weylMultiplicity_sum_weylCharacter hC y hy x, weylMultiplicity, hs,
    Set.ncard_coe_finset]

/-- The multiplicity does not depend on the Weyl filtration. -/
theorem weylMultiplicity_eq_of_filtrations (hC : C.IsFiniteType)
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    {n m : ℕ} {F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    {G : Fin (m + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) V}
    (hF : IsWeylFiltration C k ζ F) (hG : IsWeylFiltration C k ζ G) {x : I → ℤ}
    (hx : C.IsDominant x) : weylMultiplicity F x = weylMultiplicity G x := by
  have h := (weylMultiplicity_eq hC hV hF hx).trans (weylMultiplicity_eq hC hV hG hx).symm
  exact_mod_cast h

/-- The only quotient of the chain `0 ≤ V` is `V`. -/
theorem nonempty_quotient_equiv {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] :
    Nonempty (((⊤ : Submodule A M) ⧸ (⊥ : Submodule A M).submoduleOf ⊤) ≃ₗ[A] M) :=
  ⟨(Submodule.quotEquivOfEqBot _ (by
    ext v
    simp [Submodule.submoduleOf])).trans Submodule.topEquiv⟩

omit [DecidableEq I] [Fintype I] in
/-- The filtration of a Weyl module in one step has one quotient isomorphic to it. -/
theorem weylMultiplicity_self (x : I → ℤ) :
    weylMultiplicity (C := C) (ζ := ζ) (V := WeylModule C k ζ x) ![⊥, ⊤] x = 1 := by
  refine (congrArg Set.ncard (Set.eq_univ_of_forall fun j => ?_)).trans
    ((Set.ncard_univ _).trans (Nat.card_fin 1))
  rw [Subsingleton.elim j 0]
  exact nonempty_quotient_equiv

/-- The other Weyl modules of dominant highest weight do not occur in a Weyl module. -/
theorem weylMultiplicity_of_ne (hC : C.IsFiniteType) {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) (hxy : x ≠ y) :
    weylMultiplicity (C := C) (ζ := ζ) (V := WeylModule C k ζ x) ![⊥, ⊤] y = 0 := by
  refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun j hj => ?_)).trans
    (Set.ncard_empty _)
  rw [Subsingleton.elim j 0] at hj
  obtain ⟨e⟩ := hj
  obtain ⟨e'⟩ := nonempty_quotient_equiv (A := RestrictedUq (RootDatum.rootLattice C) k ζ)
    (M := WeylModule C k ζ x)
  exact hxy (eq_of_equiv hC hx hy (e'.symm.trans e))

/-- The trivial module of the quantum group of `sl₂` over the rational numbers, at `ζ = 1`, is the
Weyl module of highest weight zero. -/
theorem weylMultiplicity_trivial :
    weylMultiplicity (C := CartanDatum.typeA 1) (ζ := (1 : ℚˣ))
      (V := WeylModule (CartanDatum.typeA 1) ℚ 1 0) ![⊥, ⊤] 0 = 1 :=
  weylMultiplicity_self 0

/-- A step of the chain at which nothing happens is not counted. -/
theorem weylMultiplicity_repeated :
    weylMultiplicity (C := CartanDatum.typeA 1) (ζ := (1 : ℚˣ))
      (V := WeylModule (CartanDatum.typeA 1) ℚ 1 0) ![⊥, ⊤, ⊤] 0 = 1 := by
  have hN := WeylModule.nontrivial_of_isDominant (CartanDatum.typeA 1) (1 : ℚˣ)
    (CartanDatum.isFiniteType_typeA 1) (x := 0) fun _ => le_rfl
  rw [weylMultiplicity, Set.ncard_eq_one]
  refine ⟨0, Set.eq_singleton_iff_unique_mem.2 ⟨nonempty_quotient_equiv, fun j hj => ?_⟩⟩
  by_contra hne
  obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hne
  obtain ⟨e⟩ := hj
  obtain ⟨a, b, hab⟩ := hN
  refine hab (e.symm.injective ?_)
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ (e.symm a)
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (e.symm b)
  rw [← hu, ← hv, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_top

end Published3.QuantumGroup.WeylMultiplicitySanity
