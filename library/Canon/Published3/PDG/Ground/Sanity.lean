import Canon.Published3.PDG.Ground
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the ground ring as a p-DG algebra

* The values of the grading and of the differential; the p-DG modules over the ground ring are the
  p-complexes, and their morphisms the maps of p-complexes.
* The structure map sends `c` to `c • 1`, and it is the only morphism from the ground ring that
  preserves the unit; the zero map is another morphism.
-/

namespace Published3.PDG.GroundSanity

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] {δ : ℤ}

/-! ### The ground ring -/

/-- Value. All of `k` has degree zero. -/
theorem grading_ground (i : ℤ) : (ground k p δ).grading i = if i = 0 then ⊤ else ⊥ :=
  rfl

/-- Value. The differential is zero. -/
theorem d_ground : (ground k p δ).d = 0 :=
  rfl

/-- Property. As an algebra it is `k`. -/
theorem bijective_algebraMap_ground :
    Function.Bijective (algebraMap k (ground k p δ).carrier) :=
  Function.bijective_id

/-- Value. The field with two elements is not lost. -/
theorem nontrivial_ground : Nontrivial (ground (ZMod 2) 2 1).carrier :=
  inferInstanceAs (Nontrivial (ZMod 2))

/-- Property. Every p-complex, a graded `k`-module with a `p`-nilpotent endomorphism of degree `δ`,
is a p-DG module over the ground ring. -/
theorem exists_mod {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ℤ → Submodule k V)
    (h𝒱 : DirectSum.IsInternal 𝒱) (d : Module.End k V) (hd : ∀ i, ∀ v ∈ 𝒱 i, d v ∈ 𝒱 (i + δ))
    (hp : d ^ p = 0) :
    ∃ (M : PDG.Mod (ground k p δ)) (e : M.carrier ≃ₗ[k] V),
      (∀ i m, m ∈ M.grading i ↔ e m ∈ 𝒱 i) ∧ ∀ m, e (M.d m) = d (e m) := by
  let iV : Module (ground k p δ).carrier V := (inferInstance : Module k V)
  let M : PDG.Mod (ground k p δ) :=
    { carrier := V
      isScalarTower := ⟨fun a (b : k) v => mul_smul a b v⟩
      grading := 𝒱
      d := d
      isInternal := h𝒱
      smul_mem := fun i j (a : k) v ha hv => by
        rcases eq_or_ne i 0 with rfl | hi
        · rw [zero_add]
          exact (𝒱 j).smul_mem a hv
        · have h : a ∈ (if i = 0 then (⊤ : Submodule k k) else ⊥) := ha
          rw [if_neg hi, Submodule.mem_bot] at h
          exact (show a • v = 0 by rw [h, zero_smul]) ▸ zero_mem (𝒱 (i + j))
      map_mem := hd
      leibniz := fun (a : k) v => by
        show d (a • v) = (0 : k) • v + a • d v
        rw [zero_smul, zero_add, map_smul]
      pow_eq_zero := hp }
  exact ⟨M, LinearEquiv.refl k V, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- Property. The morphisms between such modules are the maps of p-complexes: every `k`-linear map
of degree zero that commutes with the differentials is one. -/
theorem exists_hom {M N : PDG.Mod (ground k p δ)} (f : M.carrier →ₗ[k] N.carrier)
    (hf : ∀ i, ∀ m ∈ M.grading i, f m ∈ N.grading i) (hd : ∀ m, f (M.d m) = N.d (f m)) :
    ∃ g : M ⟶ N, ∀ m, PDG.Mod.Hom.toLinearMap g m = f m := by
  have key (L : PDG.Mod (ground k p δ)) (c : k) (m : L.carrier) :
      (show (ground k p δ).carrier from c) • m = c • m := by
    have h := smul_assoc c (1 : (ground k p δ).carrier) m
    rw [one_smul] at h
    exact (congrArg (fun a : (ground k p δ).carrier => a • m) (mul_one c).symm).trans h
  exact ⟨⟨{ toFun := f
            map_add' := map_add f
            map_smul' := fun (c : k) m =>
              (congrArg f (key M c m)).trans ((map_smul f c m).trans (key N c (f m)).symm) },
    hf, hd⟩, fun _ => rfl⟩

/-! ### The structure map -/

variable (A : PDG.Alg k p δ)

/-- Value. A scalar `c` goes to `c • 1`. -/
theorem structureMap_apply (c : k) :
    (structureMap A).toNonUnitalAlgHom c = c • (1 : A.carrier) :=
  Algebra.algebraMap_eq_smul_one c

/-- Value. The unit of the field with two elements goes to the unit. -/
theorem structureMap_one :
    (structureMap (ground (ZMod 2) 2 1)).toNonUnitalAlgHom 1 = 1 :=
  rfl

/-- Property. It preserves the unit, and no other morphism from the ground ring does. -/
theorem eq_structureMap_iff (φ : PDG.AlgHom (ground k p δ) A) :
    φ = structureMap A ↔ φ.toNonUnitalAlgHom 1 = 1 := by
  constructor
  · rintro rfl
    exact map_one (Algebra.ofId k A.carrier)
  · intro h
    have h' : φ.toNonUnitalAlgHom = (structureMap A).toNonUnitalAlgHom :=
      NonUnitalAlgHom.ext fun (c : k) => by
        have h1 := map_smul φ.toNonUnitalAlgHom c 1
        rw [h] at h1
        refine Eq.trans ?_ (h1.trans (structureMap_apply A c).symm)
        exact congrArg φ.toNonUnitalAlgHom (mul_one c).symm
    obtain ⟨f, _, _⟩ := φ
    subst h'
    rfl

/-- Non-example. The zero map is a morphism from the ground ring as well, as morphisms need not
preserve the unit. -/
theorem exists_ne_structureMap [Nontrivial A.carrier] :
    ∃ φ : PDG.AlgHom (ground k p δ) A, φ ≠ structureMap A := by
  refine ⟨⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero A.d).symm⟩, fun h => ?_⟩
  exact zero_ne_one ((eq_structureMap_iff A _).1 h)

end Published3.PDG.GroundSanity
