import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.LevelAction
import Canon.Subfactor.PrincipalGraph

/-!
# The sub-bimodules cut out by the relative commutants

In a Jones tower an element `z` of `(T c)' ∩ T (a + 2 r)` cuts out the sub-bimodule of the tensor
power with `a + r` factors of the vectors that it fixes. The sub-bimodule does not change when
`z` is multiplied by the next Jones projection, and it restricts to the sub-bimodule of the same
element one level up.

## Main definitions

* `SmallIndexSubfactors.levelSubmodule`: the sub-bimodule of the vectors fixed by an element.

## Main results

* `SmallIndexSubfactors.mem_levelSubmodule`: its elements.
* `SmallIndexSubfactors.nonempty_levelSubmodule_equiv_succ`: two steps up.
* `SmallIndexSubfactors.restrictRight_levelSubmodule`: one step up.
-/

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The sub-bimodule spanned by the vectors of the tensor power with `n + 1` factors whose image
in the left ideal `T (a + 2 r) F a r` is fixed by `z`. -/
noncomputable def levelSubmodule (hJ : IsJonesTower N M T e tr) (a r n : ℕ)
    (P Q : Subalgebra ℂ (T 1)) (z : B) :
    Submodule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n) :=
  Submodule.span _ {ξ | z * idealMap hJ a r n ξ = idealMap hJ a r n ξ}

variable {a c r n : ℕ} {P Q : Subalgebra ℂ (T 1)} {z : B}

/-- The vectors fixed by an element of the relative commutant form a sub-bimodule. -/
theorem mem_levelSubmodule (hJ : IsJonesTower N M T e tr)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a)
    (hz : z ∈ relativeCommutant (T c) (T (a + 2 * r)))
    {ξ : TensorPowerSucc (baseLevel T) n} :
    ξ ∈ levelSubmodule hJ a r n P Q z ↔ z * idealMap hJ a r n ξ = idealMap hJ a r n ξ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem ξ h => exact h
  | zero => rw [map_zero, mul_zero]
  | add ξ η _ _ hξ hη => rw [map_add, mul_add, hξ, hη]
  | smul s ξ _ hξ =>
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [show (0 : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) • ξ = 0 from zero_smul (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) ξ, map_zero,
        mul_zero]
    | tmul p q =>
      obtain ⟨q, rfl⟩ := op_surjective q
      change z * idealMap hJ a r n (((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • ξ) =
        idealMap hJ a r n (((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • ξ)
      rw [idealMap_tmul_smul hJ _ _ ((hQ q).1 q.2)]
      have hzp := (Tower.mem_relativeCommutant_iff.1 hz).2 _ ((hP p).1 p.2)
      rw [← mul_assoc, ← mul_assoc, ← hzp, mul_assoc _ z, hξ]
    | add s t hs ht => rw [add_smul, map_add, mul_add, hs, ht]

/-- An idempotent of the relative commutant cuts out the range of the map that it stands for. -/
theorem levelSubmodule_eq_range (hJ : IsJonesTower N M T e tr) (hn : a + r = n + 1)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a)
    {z : relativeCommutant (T c) (T (a + 2 * r))} (hz : IsIdempotentElem z)
    {φ : Module.End (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n)}
    (hφ : ∀ ξ, idealMap hJ a r n (φ ξ) = (z : B) * idealMap hJ a r n ξ) :
    levelSubmodule hJ a r n P Q z = LinearMap.range φ := by
  ext ξ
  rw [mem_levelSubmodule hJ hP hQ z.2, LinearMap.mem_range]
  refine ⟨fun h => ⟨ξ, idealMap_injective hJ hn (by rw [hφ, h])⟩, ?_⟩
  rintro ⟨η, rfl⟩
  rw [hφ, ← mul_assoc]
  exact congrArg (· * idealMap hJ a r n η) (congrArg Subtype.val hz.eq)

/-- **One step up.** An element of `(T c)' ∩ T (2 r + 1)` cuts out, after restriction of the
right action, what it cuts out in `(T c)' ∩ T (2 r + 2)`. -/
theorem restrictRight_levelSubmodule (hJ : IsJonesTower N M T e tr)
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c)
    (hz : z ∈ relativeCommutant (T c) (T (1 + 2 * n))) :
    restrictRight (baseLevel T) P (k := n.succPNat) (levelSubmodule hJ 1 n n P ⊤ z) =
      levelSubmodule hJ 0 (n + 1) n P (baseLevel T) z := by
  have hQ : ∀ x : T 1, x ∈ (⊤ : Subalgebra ℂ (T 1)) ↔ (x : B) ∈ T 1 :=
    fun x => iff_of_true Algebra.mem_top x.2
  have hz' : z ∈ relativeCommutant (T c) (T (0 + 2 * (n + 1))) :=
    Tower.mem_relativeCommutant_of_le le_rfl (hJ.isAlgebraic.mono_le (by omega)) hz
  have hmap : ∀ ξ, idealMap hJ 0 (n + 1) n ξ = idealMap hJ 1 n n ξ * altProj e 0 (n + 1) :=
    fun ξ => (mul_assoc _ _ _).symm
  refine Submodule.ext fun (ξ : TensorPowerSucc (baseLevel T) n) => ?_
  refine Iff.trans ?_ (mem_levelSubmodule hJ hP (fun _ => Iff.rfl) hz').symm
  refine Iff.trans (mem_levelSubmodule hJ hP hQ hz (ξ := ξ)) ?_
  show z * idealMap hJ 1 n n ξ = idealMap hJ 1 n n ξ ↔ _
  rw [hmap, ← mul_assoc]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  obtain ⟨η, hη⟩ := exists_idealMap_eq hJ (a := 1) (r := n) (n := n) (by omega)
    (mul_mem (Tower.mem_of_mem_relativeCommutant hz) (idealMap_mem hJ (by omega) ξ))
  rw [mul_assoc, idealMap_mul_altProj] at hη
  rw [← hη, ← hmap, ← hmap] at h
  rw [← hη, idealMap_injective hJ (by omega) h]

/-- **Two steps up.** Multiplication with the next Jones projection does not change the
sub-bimodule that an idempotent of the relative commutant cuts out. -/
theorem nonempty_levelSubmodule_equiv_succ (hJ : IsJonesTower N M T e tr) (hn : a + r = n + 1)
    (hc : c ≤ a + 2 * r) (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c)
    (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a) (hz : z ∈ relativeCommutant (T c) (T (a + 2 * r)))
    (hz2 : IsIdempotentElem z) :
    Nonempty (levelSubmodule hJ a r n P Q z ≃ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ]
      levelSubmodule hJ a (r + 1) (n + 1) P Q (z * e (a + 2 * r + 1))) := by
  have h := hJ.isAlgebraic
  set L := idealMap hJ a r n
  set L' := idealMap hJ a (r + 1) (n + 1)
  set m := a + 2 * r with hm
  have hn' : a + (r + 1) = n + 1 + 1 := by omega
  have hL : ∀ ξ, L ξ ∈ T m := idealMap_mem hJ hn
  have hcomm : Commute (e (m + 1)) (altProj e a r) := e_commute_altProj h le_rfl
  have hz' : z * e (m + 1) ∈ relativeCommutant (T c) (T (a + 2 * (r + 1))) := by
    refine Tower.mem_relativeCommutant_iff.2 ⟨mul_mem ?_ (h.e_mem_of_le (by omega)), fun x hx => ?_⟩
    · exact h.mono_le (by omega) (Tower.mem_of_mem_relativeCommutant hz)
    · rw [mul_assoc, h.e_commute_of_le hc hx, ← mul_assoc,
        (Tower.mem_relativeCommutant_iff.1 hz).2 x hx, mul_assoc]
  have hex : ∀ ξ, ∃ η, L' η = L ξ * e (m + 1) := fun ξ => by
    obtain ⟨η, hη⟩ := exists_idealMap_eq hJ hn'
      (mul_mem (h.mono_le (by omega) (hL ξ)) (h.e_mem_of_le (k := m) (by omega)) :
        L ξ * e (m + 1) ∈ T (a + 2 * (r + 1)))
    refine ⟨η, hη.trans ?_⟩
    change L ξ * e (m + 1) * (altProj e a r * e (m + 1)) = _
    rw [← hcomm.eq, ← mul_assoc, mul_assoc _ _ (e (m + 1)), h.e_mul_self, mul_assoc, hcomm.eq,
      ← mul_assoc, idealMap_mul_altProj]
  choose f hf using hex
  have hinj : Function.Injective L' := idealMap_injective hJ hn'
  let J : TensorPowerSucc (baseLevel T) n →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ]
      TensorPowerSucc (baseLevel T) (n + 1) :=
    TensorPowerSucc.linearMapOfTmul
      (AddMonoidHom.mk' f fun ξ η => hinj (by rw [hf, map_add, map_add, hf, hf, add_mul]))
      fun p q ξ => by
        obtain ⟨q, rfl⟩ := op_surjective q
        have hq : ((q : T 1) : B) ∈ T a := (hQ q).1 q.2
        refine hinj ?_
        change L' (f (((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • ξ)) =
          L' (((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • f ξ)
        rw [hf, idealMap_tmul_smul hJ _ _ hq, idealMap_tmul_smul hJ _ _ hq, hf, mul_assoc _ (_ : B),
          ← h.e_commute_of_le (show a ≤ m by omega) hq]
        simp only [mul_assoc]
        rfl
  have hJL : ∀ ξ, L' (J ξ) = L ξ * e (m + 1) := hf
  have hmaps : ∀ ξ ∈ levelSubmodule hJ a r n P Q z,
      J ξ ∈ levelSubmodule hJ a (r + 1) (n + 1) P Q (z * e (m + 1)) := fun ξ hξ => by
    rw [mem_levelSubmodule hJ hP hQ hz] at hξ
    rw [mem_levelSubmodule hJ hP hQ hz', hJL, mul_assoc, ← mul_assoc (e (m + 1)),
      h.e_commute m (hL ξ), mul_assoc (L ξ), h.e_mul_self, ← mul_assoc, hξ]
  refine ⟨LinearEquiv.ofBijective (J.restrict hmaps) ⟨?_, ?_⟩⟩
  · refine fun ξ η hξη => Subtype.ext (idealMap_injective hJ hn (sub_eq_zero.1 ?_))
    refine h.eq_zero_of_mul_e m (h.mono m (sub_mem (hL _) (hL _))) ?_
    rw [sub_mul, ← hJL, ← hJL, sub_eq_zero]
    exact congrArg L' (congrArg Subtype.val hξη)
  · rintro ⟨η, hη⟩
    rw [mem_levelSubmodule hJ hP hQ hz'] at hη
    obtain ⟨y, hy, hye⟩ := h.exists_mul_mul_e_eq m
      ((congrArg (fun i => L' η ∈ T i) (show a + 2 * (r + 1) = m + 2 by omega)).mp
        (idealMap_mem hJ hn' η)) (one_mem _)
    rw [mul_one] at hye
    obtain ⟨w, hw, -, hwe⟩ := h.e_mul_mul_e m y hy
    obtain ⟨ξ₀, hξ₀⟩ := exists_idealMap_eq hJ hn hw
    obtain ⟨ξ, hξ⟩ := exists_idealMap_eq hJ hn
      (mul_mem (Tower.mem_of_mem_relativeCommutant hz) (hL ξ₀))
    rw [mul_assoc, idealMap_mul_altProj] at hξ
    have hξmem : ξ ∈ levelSubmodule hJ a r n P Q z := by
      rw [mem_levelSubmodule hJ hP hQ hz, hξ, ← mul_assoc, hz2.eq]
    refine ⟨⟨ξ, hξmem⟩, Subtype.ext (hinj ?_)⟩
    change L' (J ξ) = L' η
    rw [hJL, hξ, hξ₀, ← hη]
    calc z * (w * altProj e a r) * e (m + 1)
        = z * (e (m + 1) * y * e (m + 1) * altProj e a r) := by
          rw [hwe, mul_assoc z, mul_assoc w, ← hcomm.eq, ← mul_assoc w]
      _ = z * e (m + 1) * (L' η * altProj e a (r + 1)) := by
          change _ = z * e (m + 1) * (L' η * (altProj e a r * e (m + 1)))
          rw [← hcomm.eq, mul_assoc (e (m + 1)), ← hye]
          simp only [mul_assoc]
      _ = z * e (m + 1) * L' η := by rw [idealMap_mul_altProj]

end SmallIndexSubfactors
