import Canon.RepresentationTheory.Modular.Block
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod

namespace Given_37eb73be

namespace GivenExample

def target : Prop :=
    (∃ (G : Type)
      (inst1 : Group.{0} G)
      (O : Type)
      (k : Type)
      (inst4 : CommRing.{0} O)
      (inst5 : CommRing.{0} k)
      (π : RingHom.{0, 0} O k)
      (e : MonoidAlgebra.{0, 0} O G)
      (D : Subgroup.{0} G)
      (eD : MonoidAlgebra.{0, 0} k (Subtype.{1} fun (x : G) => Membership.mem.{0, 0} (Subgroup.centralizer.{0} ↑D) x))
      (i : MonoidAlgebra.{0, 0} O G),
      Nontrivial.{0} G ∧
      Nontrivial.{0} O ∧
      Nontrivial.{0} k ∧
      D ≠ ⊥ ∧
      (∃ (p : Nat), Nat.Prime p ∧ CharP k p ∧ Finite D ∧ p ∣ Nat.card D) ∧
      MonoidAlgebra.IsSourceIdempotent.{0, 0, 0} π e D eD i) ∧
    (∃ (G : Type)
      (inst1 : Group.{0} G)
      (O : Type)
      (k : Type)
      (inst4 : CommRing.{0} O)
      (inst5 : CommRing.{0} k)
      (π : RingHom.{0, 0} O k)
      (e : MonoidAlgebra.{0, 0} O G)
      (D : Subgroup.{0} G)
      (eD : MonoidAlgebra.{0, 0} k (Subtype.{1} fun (x : G) => Membership.mem.{0, 0} (Subgroup.centralizer.{0} ↑D) x))
      (i : MonoidAlgebra.{0, 0} O G),
      Nontrivial.{0} G ∧
      Nontrivial.{0} O ∧
      Nontrivial.{0} k ∧
      ¬ (MonoidAlgebra.IsSourceIdempotent.{0, 0, 0} π e D eD i))

end GivenExample

namespace GivenExampleAux

open MonoidAlgebra

/-- The cyclic group of order two. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The non-identity element of `C2`. -/
def g : C2 := Multiplicative.ofAdd 1

lemma C2_cases (x : C2) : x = 1 ∨ x = g := by
  revert x
  decide

lemma g_ne_one : g ≠ 1 := by decide

lemma one_ne_g : (1 : C2) ≠ g := by decide

lemma g_mul_g : g * g = 1 := by decide

/-- Every element of `𝔽₂[C₂]` is `a • 1 + b • g`. -/
lemma decomp (j : MonoidAlgebra (ZMod 2) C2) :
    j = single 1 (j.coeff 1) + single g (j.coeff g) := by
  ext x
  rcases C2_cases x with rfl | rfl
  · simp [g_ne_one]
  · simp [g_ne_one]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma two_mul_zmod2 (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- The only idempotents of the group algebra `𝔽₂[C₂]` are `0` and `1`. -/
lemma idem_trivial (j : MonoidAlgebra (ZMod 2) C2) (h : IsIdempotentElem j) :
    j = 0 ∨ j = 1 := by
  have hj := decomp j
  set a := j.coeff 1 with ha
  set b := j.coeff g with hb
  have hmul : j * j = single 1 (a * a + b * b) + single g (a * b + b * a) := by
    rw [hj]
    simp only [mul_add, add_mul, single_mul_single, mul_one, one_mul, g_mul_g, single_add]
    abel
  have h2 : j * j = j := h
  rw [h2] at hmul
  have hb0 : b = 0 := by
    have := congrArg (fun x => x.coeff g) hmul
    simp [one_ne_g] at this
    rw [← hb] at this
    rw [this, mul_comm b a]
    exact two_mul_zmod2 _
  rw [hb0] at hj
  simp only [single_zero, add_zero] at hj
  rcases zmod2_cases a with h0 | h1
  · left
    rw [hj, h0, single_zero]
  · right
    rw [hj, h1, one_def]

/-- The Brauer map of `1` is non-zero. -/
lemma brauer_one_ne_zero (D : Subgroup C2) :
    brauerMap D (Subgroup.centralizer (D : Set C2)) (1 : MonoidAlgebra (ZMod 2) C2) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => x.coeff 1) h
  simp [brauerMap, one_def] at h1

/-- The positive example: `G = C₂ = D`, `O = k = 𝔽₂`, `e = 1`, `e_D = 1`, `i = 1`. -/
lemma pos : MonoidAlgebra.IsSourceIdempotent (G := C2) (RingHom.id (ZMod 2))
    (1 : MonoidAlgebra (ZMod 2) C2) (⊤ : Subgroup C2) 1 (1 : MonoidAlgebra (ZMod 2) C2) where
  mul_block := mul_one 1
  fixed := fun d _ => by rw [mul_one, one_mul]
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  primitive := fun j _ _ hj _ _ => idem_trivial j hj
  brauer_ne_zero := by
    rw [map_one]
    exact brauer_one_ne_zero _
  brauer_mul := mul_one _

/-- The negative example: `i = 0` is not a source idempotent. -/
lemma neg : ¬ MonoidAlgebra.IsSourceIdempotent (G := C2) (RingHom.id (ZMod 2))
    (0 : MonoidAlgebra (ZMod 2) C2) (⊥ : Subgroup C2) 0 (0 : MonoidAlgebra (ZMod 2) C2) :=
  fun h => h.ne_zero rfl

end GivenExampleAux

namespace GivenExample

theorem solution : GivenExample.target := by
  refine ⟨⟨GivenExampleAux.C2, inferInstance, ZMod 2, ZMod 2, inferInstance, inferInstance,
    RingHom.id (ZMod 2), 1, ⊤, 1, 1, inferInstance, inferInstance, inferInstance, top_ne_bot,
    ⟨2, Nat.prime_two, inferInstance, inferInstance, ?_⟩, GivenExampleAux.pos⟩,
    ⟨GivenExampleAux.C2, inferInstance, ZMod 2, ZMod 2, inferInstance, inferInstance,
    RingHom.id (ZMod 2), 0, ⊥, 0, 0, inferInstance, inferInstance, inferInstance, GivenExampleAux.neg⟩⟩
  simp

end GivenExample

end Given_37eb73be

open CategoryTheory Limits MonoidAlgebra

universe w

variable {G : Type*} [Group G] {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

local notation "C₂" => Multiplicative (ZMod 2)
local notation "t₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-- Every element of a commutative monoid is central.
Catalogue: rt-def-defect-group-block. -/
theorem isMulCentral_of_comm {A : Type*} [CommMonoid A] (z : A) : IsMulCentral z :=
  ⟨fun a => Commute.all z a, fun b c => (mul_assoc z b c).symm, fun a b => mul_assoc a b z⟩

/-- The identity is `p`-regular for every `p`.
Catalogue: rt-def-p-regular-element. -/
theorem isPRegular_one (p : ℕ) : IsPRegular p (1 : G) := by
  unfold IsPRegular; rw [orderOf_one]; exact Nat.coprime_one_left p

/-- Non-instance: the generator of `C₂` (order 2) is not `2`-regular.
Catalogue: rt-def-p-regular-element. -/
theorem not_isPRegular_two_generator : ¬ IsPRegular 2 (Multiplicative.ofAdd (1 : ZMod 2)) := by
  unfold IsPRegular; rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; decide

/-- A Sylow `p`-subgroup is `p`-radical.
Catalogue: rt-def-p-radical-subgroup. -/
theorem Sylow.isPRadical {p : ℕ} (P : Sylow p G) : (P : Subgroup G).IsPRadical p := by
  refine ⟨P.isPGroup', fun Q hQ hp _ => ?_⟩
  have h := P.is_maximal' (P.isPGroup'.to_sup_of_normal_left' hp hQ) le_sup_left
  exact le_sup_right.trans h.le

/-- In a `p`-group `G`, the whole group is `p`-radical.
Catalogue: rt-def-p-radical-subgroup. -/
theorem Subgroup.isPRadical_top_of_isPGroup {p : ℕ} (hG : IsPGroup p G) :
    (⊤ : Subgroup G).IsPRadical p :=
  ⟨hG.to_subgroup ⊤, fun _ _ _ _ => le_top⟩

/-- Non-instance: in a nontrivial `p`-group the trivial subgroup is not `p`-radical.
Catalogue: rt-def-p-radical-subgroup. -/
theorem Subgroup.not_isPRadical_bot {p : ℕ} [Nontrivial G] (hG : IsPGroup p G) :
    ¬ (⊥ : Subgroup G).IsPRadical p := by
  rintro ⟨-, h⟩
  have hN : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ :=
    Subgroup.normalizer_eq_top ⊥
  have := h ⊤ hN.ge (hG.to_subgroup ⊤)
    ⟨fun _ _ _ => Subgroup.mem_subgroupOf.2 (Subgroup.mem_top _)⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.1 (this (Subgroup.mem_top g)))

/-- `O_p(G)` is `p`-radical, stated without `O_p`: a normal `p`-subgroup containing
every normal `p`-subgroup is `p`-radical.
Catalogue: rt-def-p-radical-subgroup. -/
theorem Subgroup.isPRadical_of_normal_of_forall_le {p : ℕ} (N : Subgroup G) [N.Normal]
    (hp : IsPGroup p N) (hmax : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P ≤ N) :
    N.IsPRadical p := by
  refine ⟨hp, fun P _ hpP hPn => hmax P ⟨fun n hn g => ?_⟩ hpP⟩
  have htop : Subgroup.normalizer (N : Set G) = ⊤ := Subgroup.normalizer_eq_top N
  have := hPn.conj_mem ⟨n, htop ▸ Subgroup.mem_top n⟩ (Subgroup.mem_subgroupOf.2 hn)
    ⟨g, htop ▸ Subgroup.mem_top g⟩
  exact Subgroup.mem_subgroupOf.1 this

/-- Agreement: `1` is a block of a field.
Catalogue: rt-def-defect-group-block. -/
theorem isBlockIdempotent_one_of_field (K : Type*) [Field K] : IsBlockIdempotent (1 : K) where
  isIdempotentElem := IsIdempotentElem.one
  isMulCentral := isMulCentral_of_comm 1
  ne_zero := one_ne_zero
  eq_zero_or_eq _ hf _ _ := IsIdempotentElem.iff_eq_zero_or_one.1 hf

/-- Non-instance: `1` is not a block of `K × K` (it splits as `(1,0) + (0,1)`).
Catalogue: rt-def-defect-group-block. -/
theorem not_isBlockIdempotent_one_prod (K : Type*) [Field K] : ¬ IsBlockIdempotent (1 : K × K) := by
  intro h
  rcases h.eq_zero_or_eq (1, 0) (Prod.ext (mul_one _) (mul_zero _)) (isMulCentral_of_comm _)
    (mul_one _) with h0 | h1
  · simpa using congrArg Prod.fst h0
  · simpa using congrArg Prod.snd h1

/-- Characterisation: `g` acts on `e · h` by conjugation, giving `e · ghg⁻¹`.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem blockConjAction_smul_of {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) (x : he.Corner) (g h : G) (hx : x.1 = e * of R G h) :
    (letI := blockConjAction he hc; (g • x).1) = e * of R G (g * h * g⁻¹) := by
  show of R G g * x.1 * of R G g⁻¹ = _
  rw [hx, ← mul_assoc, ← (hc.comm _).eq, map_mul, map_mul]; simp only [mul_assoc]

/-- Characterisation: for `G` abelian the conjugation action on a block is trivial.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem blockConjAction_smul_eq_self_of_comm {A : Type*} [CommGroup A] {e : MonoidAlgebra R A}
    (he : IsIdempotentElem e) (hc : IsMulCentral e) (x : he.Corner) (g : A) :
    (letI := blockConjAction he hc; g • x) = x :=
  Subtype.ext <| show of R A g * x.1 * of R A g⁻¹ = x.1 by
    rw [mul_comm (of R A g), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Characterisation: the `R`-algebra unit of the corner `e·RG` is `r ↦ r • e`.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem coe_algebraMap_corner {e : MonoidAlgebra R G} (he : IsIdempotentElem e) (r : R) :
    (algebraMap R he.Corner r).1 = r • e := rfl

/-- Characterisation: the conjugation action on `e·RG` is `R`-linear.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem blockConjAction_smul_smul {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) (g : G) (r : R) (x : he.Corner) :
    (letI := blockConjAction he hc; g • (r • x)) = r • (letI := blockConjAction he hc; g • x) :=
  Subtype.ext <| show of R G g * (r • x.1) * of R G g⁻¹ = r • (of R G g * x.1 * of R G g⁻¹) by
    rw [mul_smul_comm, smul_mul_assoc]

/-- Characterisation: the `R`-algebra automorphism attached to `g` is conjugation by `g`.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem blockConjAlgAut_apply_coe {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) (g : G) (x : he.Corner) :
    (blockConjAlgAut he hc g x).1 = of R G g * x.1 * of R G g⁻¹ := rfl

/-- Characterisation: `G` fixes the scalars `R · e` of the G-algebra `e·RG`.
Catalogue: rt-con-g-algebra-structure-block. -/
theorem blockConjAlgAut_algebraMap {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) (g : G) (r : R) :
    blockConjAlgAut he hc g (algebraMap R he.Corner r) = algebraMap R he.Corner r :=
  (blockConjAlgAut he hc g).commutes r

/-- Characterisation: every representation is relatively `G`-projective.
Catalogue: rt-def-defect-group-block. -/
theorem Representation.isRelativelyProjective_top (ρ : Representation R G M) :
    ρ.IsRelativelyProjective ⊤ := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  refine ⟨LinearMap.id, fun h _ => by rw [LinearMap.comp_id, LinearMap.id_comp], ?_⟩
  rw [finsum_eq_single _ ((1 : G) : G ⧸ (⊤ : Subgroup G))
    (fun q hq => absurd (Subsingleton.elim q _) hq)]
  rw [LinearMap.id_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_eq_id]

/-- `|C₂| = 2`.
Catalogue: rt-def-defect-group-block. -/
theorem card_multiplicative_zmod_two : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- Non-instance: the trivial module of `C₂` over `𝔽₂` is not projective (relative to `1`):
`Tr_1^{C₂} φ = 2φ = 0`.
Catalogue: rt-def-defect-group-block. -/
theorem Representation.not_isRelativelyProjective_bot_trivial :
    ¬ (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IsRelativelyProjective
      ⊥ := by
  classical
  rintro ⟨φ, -, hφ⟩
  rw [finsum_eq_sum_of_fintype] at hφ
  have hsum : ∑ q : Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))),
      (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (Quotient.out q) ∘ₗ φ ∘ₗ
        (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (Quotient.out q)⁻¹ =
      ∑ _q : Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))), φ :=
    Finset.sum_congr rfl fun q _ => LinearMap.ext fun v => rfl
  have h2 := hsum.symm.trans hφ
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
    Subgroup.index_bot, card_multiplicative_zmod_two, two_nsmul] at h2
  have h1 := LinearMap.congr_fun h2 1
  simp only [LinearMap.add_apply, LinearMap.id_apply] at h1
  generalize φ 1 = a at h1
  revert a; decide

/-- The trivial `𝔽₂C₂`-module has vertex `C₂` (a vertex of the trivial module of a
`p`-group in characteristic `p` is the whole group).
Catalogue: rt-def-defect-group-block. -/
theorem Representation.isVertex_top_trivial :
    (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IsVertex ⊤ := by
  refine ⟨isRelativelyProjective_top _, fun H _ hH => ?_⟩
  have : Fact (Nat.card (Multiplicative (ZMod 2))).Prime :=
    ⟨by rw [card_multiplicative_zmod_two]; exact Nat.prime_two⟩
  rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl
  · exact absurd hH not_isRelativelyProjective_bot_trivial
  · rfl

/-- Degenerate: for the trivial group, `1` is a vertex of every representation.
Catalogue: rt-def-defect-group-block. -/
theorem Representation.isVertex_bot_of_subsingleton [Subsingleton G] (ρ : Representation R G M) :
    ρ.IsVertex ⊥ :=
  ⟨Subgroup.eq_bot_of_subsingleton (⊤ : Subgroup G) ▸ ρ.isRelativelyProjective_top,
    fun _ hH _ => le_bot_iff.1 hH⟩

/-- Degenerate: a block of `R[1]` has defect group `1` (defect zero).
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.isDefectGroup_bot_of_subsingleton [Subsingleton G] {e : MonoidAlgebra R G}
    (he : IsBlockIdempotent e) : IsDefectGroup he ⊥ := by
  unfold IsDefectGroup; rw [Subgroup.map_bot]; exact Representation.isVertex_bot_of_subsingleton _

/-- Characterisation: `(g, h) · x = g x h⁻¹` in `bimoduleRep`.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.bimoduleRep_apply (gh : G × G) (x : MonoidAlgebra R G) :
    bimoduleRep gh x = of R G gh.1 * x * of R G gh.2⁻¹ := (mul_assoc _ _ _).symm

/-- A finsum over `Γ ⧸ ker ψ` of a function of `ψ(out q)` is the finsum over `A`.
Catalogue: rt-def-defect-group-block. -/
theorem finsum_quotient_out_eq {Γ A X : Type*} [Group Γ] [Group A] [AddCommMonoid X]
    (H : Subgroup Γ) (ψ : Γ →* A) (hψ : Function.Surjective ψ) (hker : ψ.ker = H) (F : A → X) :
    ∑ᶠ q : Γ ⧸ H, F (ψ (Quotient.out q)) = ∑ᶠ a, F a := by
  subst hker
  rw [← finsum_comp_equiv (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv]
  congr 1; funext q
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl

/-- In `𝔽₂C₂` every square is a scalar.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.exists_mul_self_eq_algebraMap_zmodTwo (x : MonoidAlgebra (ZMod 2) C₂) :
    ∃ c : ZMod 2, x * x = algebraMap (ZMod 2) _ c := by
  have h2 : (2 : MonoidAlgebra (ZMod 2) C₂) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) C₂)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  induction x using MonoidAlgebra.induction_on with
  | of g => exact ⟨1, by rw [← map_mul, show g * g = 1 by revert g; decide, map_one, map_one]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add]; linear_combination ha + hb + x * y * h2⟩
  | smul r x hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨r * r * c, by rw [smul_mul_smul_comm, hc, Algebra.smul_def, ← map_mul]⟩

/-- `1` is a block of `𝔽₂C₂` (the group algebra of a `p`-group in characteristic `p`).
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.isBlockIdempotent_one_zmodTwo :
    IsBlockIdempotent (1 : MonoidAlgebra (ZMod 2) C₂) where
  isIdempotentElem := IsIdempotentElem.one
  isMulCentral := isMulCentral_of_comm 1
  ne_zero := one_ne_zero
  eq_zero_or_eq f hf _ _ := by
    obtain ⟨c, hc⟩ := exists_mul_self_eq_algebraMap_zmodTwo f
    rw [hf.eq] at hc
    rw [hc]
    fin_cases c
    · left; exact map_zero _
    · right; exact map_one _

/-- On `𝔽₂C₂`, `(a, b)` acts as `(a b⁻¹, 1)` (`C₂` is abelian).
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.blockRep_one_zmodTwo_eq (a b : C₂) :
    blockRep isBlockIdempotent_one_zmodTwo.isMulCentral (a, b) =
      blockRep isBlockIdempotent_one_zmodTwo.isMulCentral (a * b⁻¹, 1) := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  show bimoduleRep (a, b) v.1 = bimoduleRep (a * b⁻¹, 1) v.1
  rw [bimoduleRep_apply, bimoduleRep_apply, map_mul, inv_one, map_one, mul_one]
  ring

/-- `C₂ = {1, t}`.
Catalogue: rt-def-defect-group-block. -/
theorem multiplicative_zmodTwo_eq_one_or (a : C₂) : a = 1 ∨ a = t₂ := by revert a; decide

/-- A sum over `C₂` has two terms.
Catalogue: rt-def-defect-group-block. -/
theorem sum_multiplicative_zmodTwo {X : Type*} [AddCommMonoid X] (f : C₂ → X) :
    ∑ a, f a = f 1 + f t₂ := by
  rw [show (Finset.univ : Finset C₂) = {1, t₂} from by decide, Finset.sum_pair (by decide)]

/-- Non-instance: `𝔽₂C₂` is not relatively `1`-projective (not projective) over `𝔽₂[C₂ × C₂]`:
the four terms of `Tr_1` cancel in pairs.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.not_isRelativelyProjective_bot_blockRep_zmodTwo :
    ¬ (blockRep isBlockIdempotent_one_zmodTwo.isMulCentral).IsRelativelyProjective ⊥ := by
  set σ := blockRep isBlockIdempotent_one_zmodTwo.isMulCentral
  rintro ⟨φ, -, hφ⟩
  have := finsum_quotient_out_eq (⊥ : Subgroup (C₂ × C₂)) (MonoidHom.id _)
    Function.surjective_id (MonoidHom.ker_id) (fun γ => σ γ ∘ₗ φ ∘ₗ σ γ⁻¹)
  simp only [MonoidHom.id_apply] at this
  rw [this, finsum_eq_sum_of_fintype, Fintype.sum_prod_type] at hφ
  simp only [Prod.inv_mk, sum_multiplicative_zmodTwo] at hφ
  rw [blockRep_one_zmodTwo_eq 1 t₂, blockRep_one_zmodTwo_eq t₂ t₂,
    blockRep_one_zmodTwo_eq 1⁻¹ t₂⁻¹, blockRep_one_zmodTwo_eq t₂⁻¹ t₂⁻¹,
    blockRep_one_zmodTwo_eq t₂⁻¹ 1⁻¹,
    show (1 : C₂) * t₂⁻¹ = t₂ by decide, show t₂ * t₂⁻¹ = 1 by decide,
    show (1 : C₂)⁻¹ * t₂⁻¹⁻¹ = t₂ by decide, show t₂⁻¹ * t₂⁻¹⁻¹ = 1 by decide,
    show t₂⁻¹ * (1 : C₂)⁻¹⁻¹ = t₂ by decide, show (1 : C₂)⁻¹ = 1 by decide] at hφ
  set X := σ (1, 1) ∘ₗ φ ∘ₗ σ (1, 1)
  set Y := σ (t₂, 1) ∘ₗ φ ∘ₗ σ (t₂, 1)
  have hφ' : X + Y + (Y + X) = LinearMap.id := hφ
  have h0 : (LinearMap.id : Module.End (ZMod 2)
      (LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : MonoidAlgebra (ZMod 2) C₂)))) = 0 := by
    rw [← hφ', show X + Y + (Y + X) = (2 : ZMod 2) • (X + Y) by rw [two_smul]; abel,
      show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have h1 := congrArg Subtype.val (LinearMap.congr_fun h0 ⟨1, 1, mul_one 1⟩)
  exact one_ne_zero h1

/-- `δ(C₂) = ker((a, b) ↦ a b⁻¹)`.
Catalogue: rt-def-defect-group-block. -/
theorem ker_divMonoidHom_multiplicative_zmodTwo : (divMonoidHom : C₂ × C₂ →* C₂).ker =
    (⊤ : Subgroup C₂).map ((MonoidHom.id C₂).prod (MonoidHom.id C₂)) := by
  ext ⟨a, b⟩
  rw [MonoidHom.mem_ker, show divMonoidHom (a, b) = a / b from rfl, div_eq_one]
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, MonoidHom.prod_apply,
    MonoidHom.id_apply, Prod.mk.injEq]
  exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨x, h1, h2⟩ => h1 ▸ h2⟩

/-- `x ↦ x(1) · 1` on `𝔽₂C₂`. -/
private noncomputable def coeffOneProj : Module.End (ZMod 2)
    (LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : MonoidAlgebra (ZMod 2) C₂))) where
  toFun v := ⟨v.1.coeff 1 • 1, v.1.coeff 1 • 1, one_mul _⟩
  map_add' v w := Subtype.ext <| show (v.1 + w.1).coeff 1 • (1 : MonoidAlgebra (ZMod 2) C₂) =
      v.1.coeff 1 • 1 + w.1.coeff 1 • 1 by rw [coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r v := Subtype.ext <| show (r • v.1).coeff 1 • (1 : MonoidAlgebra (ZMod 2) C₂) =
      r • (v.1.coeff 1 • 1) by rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

/-- `x = x(1) · 1 + x(t) · t` in `𝔽₂C₂`.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.coeff_one_smul_add_coeff_smul_zmodTwo (x : MonoidAlgebra (ZMod 2) C₂) :
    x.coeff 1 • (1 : MonoidAlgebra (ZMod 2) C₂) + x.coeff t₂ • of (ZMod 2) C₂ t₂ = x := by
  rw [← coeff_inj]; ext g
  have h1 : t₂ ≠ 1 := by decide
  rcases multiplicative_zmodTwo_eq_one_or g with rfl | rfl <;>
    simp [of_apply, one_def, h1, h1.symm]

/-- Characterisation: `𝔽₂C₂` is relatively `δ(C₂)`-projective over `𝔽₂[C₂ × C₂]`.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.isRelativelyProjective_diag_blockRep_zmodTwo :
    (blockRep isBlockIdempotent_one_zmodTwo.isMulCentral).IsRelativelyProjective
      ((⊤ : Subgroup C₂).map ((MonoidHom.id C₂).prod (MonoidHom.id C₂))) := by
  set σ := blockRep isBlockIdempotent_one_zmodTwo.isMulCentral
  have hσ : ∀ γ : C₂ × C₂, σ γ = σ (divMonoidHom γ, 1) := fun γ => by
    rw [blockRep_one_zmodTwo_eq γ.1 γ.2, show divMonoidHom γ = γ.1 / γ.2 from rfl,
      div_eq_mul_inv]
  have hval : ∀ (c : C₂) w, (σ (c, 1) w).1 = of (ZMod 2) C₂ c * w.1 := fun c w => by
    show bimoduleRep (c, 1) w.1 = of (ZMod 2) C₂ c * w.1
    rw [bimoduleRep_apply, inv_one, map_one, mul_one]
  refine ⟨coeffOneProj, fun h hh => ?_, ?_⟩
  · rw [← ker_divMonoidHom_multiplicative_zmodTwo, MonoidHom.mem_ker] at hh
    rw [hσ h, hh, Prod.mk_one_one, map_one, Module.End.one_eq_id, LinearMap.id_comp,
      LinearMap.comp_id]
  · have hterm : ∀ γ : C₂ × C₂, σ γ ∘ₗ coeffOneProj ∘ₗ σ γ⁻¹ =
        σ (divMonoidHom γ, 1) ∘ₗ coeffOneProj ∘ₗ σ ((divMonoidHom γ)⁻¹, 1) := fun γ => by
      rw [hσ γ, hσ γ⁻¹, map_inv]
    simp only [hterm]
    rw [finsum_quotient_out_eq _ divMonoidHom (fun a => ⟨(a, 1), div_one a⟩)
      ker_divMonoidHom_multiplicative_zmodTwo (fun c => σ (c, 1) ∘ₗ coeffOneProj ∘ₗ σ (c⁻¹, 1)),
      finsum_eq_sum_of_fintype, sum_multiplicative_zmodTwo]
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hproj : ∀ w, (coeffOneProj w).1 = w.1.coeff 1 • (1 : MonoidAlgebra (ZMod 2) C₂) :=
      fun _ => rfl
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, hval, hproj,
      LinearMap.id_apply]
    simp only [of_apply, coeff_single_mul_apply, inv_inv, mul_one, one_mul, mul_smul_comm]
    conv_rhs => rw [← coeff_one_smul_add_coeff_smul_zmodTwo v.1]
    rw [of_apply]; rfl

/-- Characterisation: `δ(C₂)` is a vertex of `𝔽₂C₂` over `𝔽₂[C₂ × C₂]`.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.isVertex_diag_blockRep_zmodTwo :
    (blockRep isBlockIdempotent_one_zmodTwo.isMulCentral).IsVertex
      ((⊤ : Subgroup C₂).map ((MonoidHom.id C₂).prod (MonoidHom.id C₂))) := by
  refine ⟨isRelativelyProjective_diag_blockRep_zmodTwo, fun H hHQ hH => ?_⟩
  rw [← ker_divMonoidHom_multiplicative_zmodTwo] at hHQ ⊢
  have hdiag : ∀ a b : C₂, divMonoidHom (a, b) = 1 → a = b := fun a b h => div_eq_one.1 h
  by_cases ht : ((t₂, t₂) : C₂ × C₂) ∈ H
  · refine le_antisymm hHQ fun ⟨a, b⟩ hγ => ?_
    obtain rfl := hdiag a b (MonoidHom.mem_ker.1 hγ)
    rcases multiplicative_zmodTwo_eq_one_or a with rfl | rfl
    · exact H.one_mem
    · exact ht
  · refine absurd ?_ not_isRelativelyProjective_bot_blockRep_zmodTwo
    convert hH
    refine (eq_bot_iff.2 fun ⟨a, b⟩ hγ => ?_).symm
    obtain rfl := hdiag a b (MonoidHom.mem_ker.1 (hHQ hγ))
    rcases multiplicative_zmodTwo_eq_one_or a with rfl | rfl
    · exact Subgroup.mem_bot.2 rfl
    · exact absurd hγ ht

/-- The block `1` of `𝔽₂C₂` has defect group `C₂` (a `p`-group in characteristic `p`).
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.isDefectGroup_top_zmodTwo : IsDefectGroup isBlockIdempotent_one_zmodTwo ⊤ :=
  isVertex_diag_blockRep_zmodTwo

/-- Non-instance: the block `1` of `𝔽₂C₂` does not have defect zero.
Catalogue: rt-def-defect-group-block. -/
theorem MonoidAlgebra.not_isDefectGroup_bot_zmodTwo :
    ¬ IsDefectGroup isBlockIdempotent_one_zmodTwo ⊥ := by
  unfold IsDefectGroup; rw [Subgroup.map_bot]
  exact fun h => not_isRelativelyProjective_bot_blockRep_zmodTwo h.1

/-- Agreement: for `H = 1`, `J = G` the Brauer map keeps every coefficient.
Catalogue: rt-def-brauer-correspondent. -/
theorem MonoidAlgebra.coeff_brauerMap_bot_top (x : MonoidAlgebra R G) (j : (⊤ : Subgroup G)) :
    (brauerMap ⊥ ⊤ x).coeff j = x.coeff j := by
  simp only [brauerMap, coeff_ofCoeff, Finsupp.filter_apply, Finsupp.comapDomain_apply]
  rw [if_pos (Subgroup.mem_centralizer_iff.2 fun h hh => by
    rw [Subgroup.mem_bot.1 (SetLike.mem_coe.1 hh)]; simp)]

/-- Characterisation: the Brauer map kills the coefficients outside `C_G(H)`.
Catalogue: rt-def-brauer-correspondent. -/
theorem MonoidAlgebra.coeff_brauerMap_eq_zero (H J : Subgroup G) (x : MonoidAlgebra R G) (j : J)
    (hj : (j : G) ∉ Subgroup.centralizer (H : Set G)) : (brauerMap H J x).coeff j = 0 := by
  simp only [brauerMap, coeff_ofCoeff, Finsupp.filter_apply, Finsupp.comapDomain_apply]
  rw [if_neg hj]

/-- Non-instance: `0` is not a source idempotent.
Catalogue: rt-def-source-idempotent. -/
theorem MonoidAlgebra.not_isSourceIdempotent_zero {O k : Type*} [CommRing O] [CommRing k]
    (π : O →+* k) (e : MonoidAlgebra O G) (D : Subgroup G)
    (eD : MonoidAlgebra k (Subgroup.centralizer (D : Set G))) :
    ¬ IsSourceIdempotent π e D eD 0 :=
  fun h => h.ne_zero rfl

/-- Degenerate: the zero idempotent has no source idempotent (`i ∈ OGe` forces `i = 0`).
Catalogue: rt-def-source-idempotent. -/
theorem MonoidAlgebra.not_isSourceIdempotent_of_zero {O k : Type*} [CommRing O] [CommRing k]
    (π : O →+* k) (D : Subgroup G) (eD : MonoidAlgebra k (Subgroup.centralizer (D : Set G)))
    (i : MonoidAlgebra O G) : ¬ IsSourceIdempotent π 0 D eD i :=
  fun h => h.ne_zero (by simpa using h.mul_block.symm)

/-- If every `g` acts on `e` by a scalar, `f · e` is a scalar multiple of `e`.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.exists_mul_eq_smul {K : Type*} [CommRing K] [IsDomain K]
    {e : MonoidAlgebra K G} (χ : G → K) (hχ : ∀ g, of K G g * e = χ g • e)
    (f : MonoidAlgebra K G) : ∃ c : K, f * e = c • e := by
  induction f using MonoidAlgebra.induction_on with
  | of g => exact ⟨χ g, hχ g⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [add_mul, ha, hb, add_smul]⟩
  | smul r x hx => obtain ⟨a, ha⟩ := hx; exact ⟨r * a, by rw [smul_mul_assoc, ha, mul_smul]⟩

/-- An idempotent `e ≠ 0` on which `G` acts by scalars is primitive.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.eq_zero_or_eq_of_mul_eq_smul {K : Type*} [CommRing K] [IsDomain K]
    {e : MonoidAlgebra K G} (he : IsIdempotentElem e) (h0 : e ≠ 0) (χ : G → K)
    (hχ : ∀ g, of K G g * e = χ g • e) {f : MonoidAlgebra K G} (hf : IsIdempotentElem f)
    (hfe : f * e = f) : f = 0 ∨ f = e := by
  obtain ⟨c, hc⟩ := exists_mul_eq_smul χ hχ f
  rw [hfe] at hc
  have h2 : (c * (c - 1)) • e = 0 := by
    have := hf.eq
    rw [hc, smul_mul_smul_comm, he.eq] at this
    rw [mul_sub, mul_one, sub_smul, this, sub_self]
  obtain ⟨g, hg⟩ : ∃ g, e.coeff g ≠ 0 := by
    by_contra hne
    simp only [ne_eq, not_exists, not_not] at hne
    exact h0 (coeff_injective (Finsupp.ext hne))
  have h3 : c * (c - 1) * e.coeff g = 0 := congrArg (fun x => x.coeff g) h2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hg) with h' | h'
  · left; rw [hc, h', zero_smul]
  · right; rw [hc, sub_eq_zero.1 h', one_smul]

/-- A nonzero central idempotent on which `G` acts by scalars is a block.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.isBlockIdempotent_of_mul_of {K : Type*} [CommRing K] [IsDomain K]
    {e : MonoidAlgebra K G} (he : IsIdempotentElem e) (hc : IsMulCentral e) (h0 : e ≠ 0)
    (χ : G → K) (hχ : ∀ g, of K G g * e = χ g • e) : IsBlockIdempotent e :=
  ⟨he, hc, h0, fun _ hf _ hfe => eq_zero_or_eq_of_mul_eq_smul he h0 χ hχ hf hfe⟩

/-- For `G` trivial, `g · 1 = 1 · 1`.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.of_mul_one_of_subsingleton {K : Type*} [Field K] [Subsingleton G] (g : G) :
    of K G g * 1 = (fun _ => (1 : K)) g • 1 := by
  rw [Subsingleton.elim g 1, map_one, one_mul, one_smul]

/-- Agreement: `1` is a block of `K[1] ≅ K`.
Catalogue: rt-def-block-ring. -/
theorem MonoidAlgebra.isBlockIdempotent_one_of_subsingleton {K : Type*} [Field K]
    [Subsingleton G] : IsBlockIdempotent (1 : MonoidAlgebra K G) :=
  isBlockIdempotent_of_mul_of IsIdempotentElem.one Set.one_mem_center one_ne_zero _
    of_mul_one_of_subsingleton

open scoped Classical in
/-- Characterisation: the Brauer map keeps exactly the coefficients in `C_G(H) ∩ J`.
Catalogue: rt-def-brauer-morphism. -/
theorem MonoidAlgebra.coeff_brauerMap (H J : Subgroup G) (x : MonoidAlgebra R G) (j : J) :
    (brauerMap H J x).coeff j =
      if (j : G) ∈ Subgroup.centralizer (H : Set G) then x.coeff j else 0 := by
  simp only [brauerMap, coeff_ofCoeff, Finsupp.filter_apply, Finsupp.comapDomain_apply]

/-- For `G` trivial the Brauer map `Br_1 : R[G] → R[G]` sends `1` to `1`.
Catalogue: rt-def-brauer-morphism. -/
theorem MonoidAlgebra.brauerMap_bot_top_one_of_subsingleton [Subsingleton G] :
    brauerMap ⊥ ⊤ (1 : MonoidAlgebra R G) = 1 := by
  rw [← coeff_inj]; ext j
  rw [coeff_brauerMap_bot_top, Subsingleton.elim j 1, OneMemClass.coe_one, coeff_one_one,
    coeff_one_one]

/-- Agreement: for `G` trivial, `1` is a source idempotent of the block `1` for `(1, 1)`.
Catalogue: rt-def-source-idempotent. -/
theorem MonoidAlgebra.isSourceIdempotent_one_of_subsingleton {k : Type*} [Field k]
    [Subsingleton G] :
    IsSourceIdempotent (RingHom.id k) (1 : MonoidAlgebra k G) ⊥ 1 1 where
  mul_block := mul_one 1
  fixed _ _ := by rw [one_mul, mul_one]
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  primitive _ _ _ hj _ _ := eq_zero_or_eq_of_mul_eq_smul IsIdempotentElem.one one_ne_zero _
    of_mul_one_of_subsingleton hj (mul_one _)
  brauer_ne_zero := by
    rw [map_one]
    intro h
    have h1 := congrArg (fun x => x.coeff 1) h
    simp only [coeff_brauerMap, OneMemClass.coe_one, Subgroup.one_mem, if_true,
      coeff_one_one] at h1
    exact one_ne_zero h1
  brauer_mul := mul_one _

/-- `t² = 1` in `𝔽₃C₂`.
Catalogue: rt-def-brauer-correspondent. -/
theorem MonoidAlgebra.of_mul_self_zmodThree : of (ZMod 3) C₂ t₂ * of (ZMod 3) C₂ t₂ = 1 := by
  rw [← map_mul, ← map_one (of (ZMod 3) C₂)]; rfl

/-- `3 = 0` in `𝔽₃C₂`.
Catalogue: rt-def-brauer-correspondent. -/
theorem MonoidAlgebra.three_eq_zero_zmodThree : (3 : MonoidAlgebra (ZMod 3) C₂) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) (MonoidAlgebra (ZMod 3) C₂)) 3,
    show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]

/-- Agreement: `e₊ = (1 + t)/2 = 2(1 + t)` is a block of `𝔽₃C₂`.
Catalogue: rt-def-brauer-correspondent. -/
theorem MonoidAlgebra.isBlockIdempotent_two_mul_one_add_zmodThree :
    IsBlockIdempotent (2 * (1 + of (ZMod 3) C₂ t₂)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hi : IsIdempotentElem (2 * (1 + of (ZMod 3) C₂ t₂)) := by
    have h3 := three_eq_zero_zmodThree
    have hu := of_mul_self_zmodThree
    show (2 * (1 + of (ZMod 3) C₂ t₂)) * (2 * (1 + of (ZMod 3) C₂ t₂)) = _
    linear_combination 4 * hu + (2 * of (ZMod 3) C₂ t₂ + 2) * h3
  refine isBlockIdempotent_of_mul_of hi (isMulCentral_of_comm _) ?_ (fun _ => 1) fun g => ?_
  · intro h
    have := congrArg (lift (ZMod 3) (ZMod 3) C₂ 1) h
    rw [map_mul (lift (ZMod 3) (ZMod 3) C₂ 1), map_add (lift (ZMod 3) (ZMod 3) C₂ 1),
      map_one (lift (ZMod 3) (ZMod 3) C₂ 1), lift_of, map_zero (lift (ZMod 3) (ZMod 3) C₂ 1),
      map_ofNat (lift (ZMod 3) (ZMod 3) C₂ 1), MonoidHom.one_apply] at this
    exact absurd this (by clear hi; decide +revert)
  · rw [one_smul]
    rcases multiplicative_zmodTwo_eq_one_or g with rfl | rfl
    · rw [map_one, one_mul]
    · have := of_mul_self_zmodThree; linear_combination 2 * this

/-- `Br_1(e₊)` is `e₊` read in `𝔽₃[⊤]`.
Catalogue: rt-def-brauer-morphism. -/
theorem MonoidAlgebra.brauerMap_two_mul_one_add_zmodThree :
    brauerMap ⊥ ⊤ (2 * (1 + of (ZMod 3) C₂ t₂)) =
      2 * (1 + of (ZMod 3) (⊤ : Subgroup C₂) ⟨t₂, Subgroup.mem_top _⟩) := by
  rw [← coeff_inj]; ext j
  rw [coeff_brauerMap_bot_top]
  have h1 : t₂ ≠ 1 := by decide
  rcases multiplicative_zmodTwo_eq_one_or j.1 with h | h <;>
    · obtain rfl : j = ⟨_, Subgroup.mem_top _⟩ := Subtype.ext h
      simp [two_mul, of_apply, one_def, h1, h1.symm, Subtype.ext_iff, Finsupp.single_apply]

section Finite

variable [Fintype G]

/-- Degenerate: `CF(G,0;R) = 0`.
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.blockClassFunctions_zero :
    blockClassFunctions (0 : MonoidAlgebra R G) = ⊥ := by
  refine eq_bot_iff.2 fun α hα => (Submodule.mem_bot R).2 (funext fun g => ?_)
  simp only [blockClassFunctions, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hα
  simpa using hα.2 g

/-- Agreement: constant functions lie in `CF(G,1;R)` (all class functions).
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.const_mem_blockClassFunctions_one (r : R) :
    (fun _ : G => r) ∈ blockClassFunctions (1 : MonoidAlgebra R G) := by
  classical
  simp [blockClassFunctions, show (1 : MonoidAlgebra R G).coeff = Finsupp.single 1 1 from rfl,
    Finsupp.single_apply]

/-- Degenerate: for `ℓ = 1` every element is `ℓ`-regular, so `CF_{1'} = CF`.
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.blockClassFunctionsRegular_one (e : MonoidAlgebra R G) :
    blockClassFunctionsRegular 1 e = blockClassFunctions e :=
  inf_eq_left.2 (le_iInf fun g => le_iInf fun hg =>
    absurd (show IsPRegular 1 g from Nat.coprime_one_right _) hg)

/-- Characterisation: functions in `CF_{ℓ'}(G,e;R)` vanish at non-`ℓ`-regular elements.
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.apply_eq_zero_of_mem_blockClassFunctionsRegular {ℓ : ℕ}
    {e : MonoidAlgebra R G} {α : G → R} (hα : α ∈ blockClassFunctionsRegular ℓ e) {g : G}
    (hg : ¬ IsPRegular ℓ g) : α g = 0 := by
  have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hα).2 g) hg
  simpa using this

/-- `⟨1, 1⟩_G = 1` in characteristic zero (the normalisation `1/|G|`).
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.classFunctionInner_one_one {K : Type*} [Field K] [CharZero K] :
    classFunctionInner (G := G) (fun _ => (1 : K)) (fun _ => 1) = 1 := by
  simp [classFunctionInner, Fintype.card_ne_zero]

open scoped Classical in
/-- The indicator of `{1}` lies in `CF_{ℓ'}(G,1;R)` (`1` is `ℓ`-regular).
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.indicator_one_mem_blockClassFunctionsRegular (ℓ : ℕ) :
    (fun g : G => if g = 1 then (1 : R) else 0) ∈
      blockClassFunctionsRegular ℓ (1 : MonoidAlgebra R G) := by
  simp [blockClassFunctionsRegular, blockClassFunctions,
    show (1 : MonoidAlgebra R G).coeff = Finsupp.single 1 1 from rfl, Finsupp.single_apply]
  intro g hg hg1
  exact absurd (hg1 ▸ isPRegular_one ℓ) hg

/-- Non-instance: the constant `1` is not in `CF_{2'}(C₂,1;R)` (it is nonzero at `t`).
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.const_one_notMem_blockClassFunctionsRegular_two [Nontrivial R] :
    (fun _ => (1 : R)) ∉ blockClassFunctionsRegular 2 (1 : MonoidAlgebra R C₂) :=
  fun h => one_ne_zero (apply_eq_zero_of_mem_blockClassFunctionsRegular h
    not_isPRegular_two_generator)

open scoped Classical in
/-- Agreement: on irreducible characters `⟨χ_V, χ_W⟩_G = δ_{V ≅ W}` (Mathlib's orthonormality).
Catalogue: rt-def-central-functions-relative-block-idempotent-their-support-va. -/
theorem MonoidAlgebra.classFunctionInner_character {K : Type*} [Field K] [IsAlgClosed K]
    [Invertible (Nat.card G : K)] (V W : FDRep K G) [Simple V] [Simple W] :
    classFunctionInner V.character W.character = if Nonempty (V ≅ W) then 1 else 0 := by
  rw [classFunctionInner, ← Nat.card_eq_fintype_card]
  simpa using FDRep.char_orthonormal V W

/-- Characterisation: `d(e) ≤ v_ℓ(|G|)`.
Catalogue: rt-def-defect-block. -/
theorem MonoidAlgebra.blockDefect_le {K : Type*} [Field K] (ℓ : ℕ) (e : MonoidAlgebra K G) :
    blockDefect ℓ e ≤ padicValNat ℓ (Fintype.card G) := by
  have key : ∀ (S : Set ℤ) (m : ℤ), 0 ≤ m → (∀ n ∈ S, n ≤ m) → sSup S ≤ m := fun S m hm h => by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Int.csSup_empty]; exact hm
    · exact csSup_le hne h
  exact key _ _ (Int.natCast_nonneg _) (by rintro n ⟨V, -, -, rfl⟩; omega)

/-- Characterisation: each irreducible `χ` of `KGe` has `v_ℓ(|G|/χ(1)) ≤ d(e)`.
Catalogue: rt-def-defect-block. -/
theorem MonoidAlgebra.sub_le_blockDefect {K : Type*} [Field K] (ℓ : ℕ) (e : MonoidAlgebra K G)
    (V : FDRep K G) (hV : Simple V) (he : Representation.asAlgebraHom V.ρ e = 1) :
    (padicValNat ℓ (Fintype.card G) : ℤ) - padicValNat ℓ (Module.finrank K V) ≤ blockDefect ℓ e :=
  le_csSup ⟨padicValNat ℓ (Fintype.card G), by rintro n ⟨W, -, -, rfl⟩; omega⟩ ⟨V, hV, he, rfl⟩

/-- Characterisation: heights of characters in a block are nonnegative.
Catalogue: rt-def-height-irreducible-character. -/
theorem FDRep.height_nonneg {K : Type*} [Field K] (ℓ : ℕ) (e : MonoidAlgebra K G)
    (V : FDRep K G) (hV : Simple V) (he : Representation.asAlgebraHom V.ρ e = 1) :
    0 ≤ FDRep.height ℓ e V := by
  have := MonoidAlgebra.sub_le_blockDefect ℓ e V hV he
  unfold FDRep.height; omega

/-- Characterisation: heights differ by the difference of `ℓ`-valuations of the degrees.
Catalogue: rt-def-height-irreducible-character. -/
theorem FDRep.height_sub_height {K : Type*} [Field K] (ℓ : ℕ) (e : MonoidAlgebra K G)
    (V W : FDRep K G) : FDRep.height ℓ e V - FDRep.height ℓ e W =
      (padicValNat ℓ (Module.finrank K V) : ℤ) - padicValNat ℓ (Module.finrank K W) := by
  unfold FDRep.height; omega

omit [Fintype G] in
/-- The trivial one-dimensional representation is simple.
Catalogue: rt-def-defect-block. -/
theorem FDRep.simple_trivial {K : Type*} [Field K] :
    Simple (FDRep.of (Representation.trivial K G K)) := by
  have : (Action.forget (FGModuleCat K) G).ReflectsIsomorphisms :=
    ⟨fun f (_ : IsIso f.hom) => Action.isIso_of_hom_isIso f⟩
  have : Simple ((forget₂ (FGModuleCat K) (ModuleCat K)).obj
      ((Action.forget (FGModuleCat K) G).obj (FDRep.of (Representation.trivial K G K)))) :=
    simple_of_finrank_eq_one (k := K) (Module.finrank_self K)
  have := (forget₂ (FGModuleCat K) (ModuleCat K)).simple_of_simple_obj
    ((Action.forget (FGModuleCat K) G).obj (FDRep.of (Representation.trivial K G K)))
  exact (Action.forget (FGModuleCat K) G).simple_of_simple_obj _

omit [Fintype G] in
/-- The trivial representation has dimension `1`.
Catalogue: rt-def-defect-block. -/
theorem FDRep.finrank_trivial {K : Type*} [Field K] :
    Module.finrank K (FDRep.of (Representation.trivial K G K)) = 1 :=
  Module.finrank_self K

/-- Degenerate: `0` has no irreducible character (a simple `V` is nonzero), so `d(0) = 0`.
Catalogue: rt-def-defect-block. -/
theorem MonoidAlgebra.blockDefect_zero {K : Type*} [Field K] (ℓ : ℕ) :
    blockDefect ℓ (0 : MonoidAlgebra K G) = 0 := by
  suffices h : ∀ n, n ∉ {n : ℤ | ∃ V : FDRep K G, Simple V ∧
      Representation.asAlgebraHom V.ρ (0 : MonoidAlgebra K G) = 1 ∧
      n = (padicValNat ℓ (Fintype.card G) : ℤ) - padicValNat ℓ (Module.finrank K V)} by
    rw [blockDefect, Set.eq_empty_of_forall_notMem h, Int.csSup_empty]
  rintro n ⟨V, hV, h, -⟩
  rw [map_zero] at h
  refine id_nonzero V ?_
  ext v
  exact (congrArg (fun φ : Module.End K V => φ v) h).symm

/-- The idempotent `1` has defect `d(1) = v_ℓ(|G|)`, attained by the trivial character.
Catalogue: rt-def-defect-block. -/
theorem MonoidAlgebra.blockDefect_one {K : Type*} [Field K] (ℓ : ℕ) :
    blockDefect ℓ (1 : MonoidAlgebra K G) = padicValNat ℓ (Fintype.card G) := by
  refine le_antisymm (blockDefect_le ℓ 1) ?_
  have := sub_le_blockDefect ℓ 1 (FDRep.of (Representation.trivial K G K)) FDRep.simple_trivial
    (map_one _)
  rwa [FDRep.finrank_trivial, padicValNat_one_right, Nat.cast_zero, sub_zero] at this

/-- The trivial character has height `0` in the block `1`.
Catalogue: rt-def-height-irreducible-character. -/
theorem FDRep.height_trivial {K : Type*} [Field K] (ℓ : ℕ) :
    FDRep.height ℓ (1 : MonoidAlgebra K G) (FDRep.of (Representation.trivial K G K)) = 0 := by
  rw [FDRep.height, MonoidAlgebra.blockDefect_one, FDRep.finrank_trivial, padicValNat_one_right,
    sub_self, Nat.cast_zero, add_zero]

end Finite

/-- Characterisation: `Λ(1)` is the Euler characteristic `Σ (-1)^i dim V_i`.
Catalogue: rt-con-lefschetz-character. -/
theorem FDRep.lefschetzCharacter_one {K : Type*} [Field K] {n : ℕ} (V : Fin n → FDRep K G) :
    FDRep.lefschetzCharacter V 1 = ∑ i : Fin n, (-1) ^ i.val * (Module.finrank K (V i) : K) := by
  simp only [FDRep.lefschetzCharacter, FDRep.char_one]

/-- The same representation in degrees 0 and 1 contributes `Λ = 0` (alternating sign).
Catalogue: rt-con-lefschetz-character. -/
theorem FDRep.lefschetzCharacter_pair {K : Type*} [Field K] (W : FDRep K G) (g : G) :
    FDRep.lefschetzCharacter ![W, W] g = 0 := by
  simp [FDRep.lefschetzCharacter, Fin.sum_univ_two]

/-- The action on a point has the single stabiliser `G`.
Catalogue: rt-con-lefschetz-character. -/
theorem MulAction.stabilizerSubgroups_unit :
    MulAction.stabilizerSubgroups (G := G) Unit = {⊤} := by
  ext S
  simp only [MulAction.stabilizerSubgroups, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact eq_top_iff.2 fun g _ => MulAction.mem_stabilizer_iff.2 (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨(), eq_top_iff.2 fun g _ => MulAction.mem_stabilizer_iff.2 (Subsingleton.elim _ _)⟩

/-- The regular action of `G` on itself has the single stabiliser `1`.
Catalogue: rt-con-lefschetz-character. -/
theorem MulAction.stabilizerSubgroups_self : MulAction.stabilizerSubgroups (G := G) G = {⊥} := by
  ext S
  simp only [MulAction.stabilizerSubgroups, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact eq_bot_iff.2 fun g hg =>
      Subgroup.mem_bot.2 (by simpa using MulAction.mem_stabilizer_iff.1 hg)
  · rintro rfl
    exact ⟨1, eq_bot_iff.2 fun g hg =>
      Subgroup.mem_bot.2 (by simpa using MulAction.mem_stabilizer_iff.1 hg)⟩

namespace CategoryTheory.Abelian

variable {C : Type*} [Category C] [Abelian C] {X : Type*}

open Relation in
/-- Characterisation: a nonzero map `Z a → Z b` puts `a` and `b` in the same block.
Catalogue: rt-def-block. -/
theorem blockSetoid_of_hom [HasExt.{w} C] (Z : X → C) {a b : X} (f : Z a ⟶ Z b) (hf : f ≠ 0) :
    _root_.Quotient.mk (blockSetoid.{w} Z) a = _root_.Quotient.mk _ b :=
  _root_.Quotient.sound <| by apply EqvGen.rel; exact Or.inl ⟨f, hf⟩

open Relation in
/-- Characterisation: blocks are symmetric: `Ext¹(Z a, Z b) ≠ 0` puts `b` in the block of `a`.
Catalogue: rt-def-block. -/
theorem blockSetoid_of_ext [HasExt.{w} C] (Z : X → C) {a b : X}
    (h : Nontrivial (Ext.{w} (Z a) (Z b) 1)) :
    _root_.Quotient.mk (blockSetoid.{w} Z) b = _root_.Quotient.mk _ a :=
  _root_.Quotient.sound <| by apply EqvGen.symm; apply EqvGen.rel; exact Or.inr h

/-- Characterisation: filtrations are monotone in the admissible factors (`V_A(b) ⊆ V_A`).
Catalogue: rt-def-block. -/
theorem HasStandardFiltration.mono {Z : X → C} {S T : Set X} (hST : S ⊆ T) {N : C}
    (h : HasStandardFiltration Z S N) : HasStandardFiltration Z T N := by
  induction h with
  | zero N hN => exact .zero N hN
  | extension U ν hU hν hiso _ ih => exact .extension U ν hU (hST hν) hiso ih

/-- Non-instance: with no admissible factors only zero objects are filtered.
Catalogue: rt-def-block. -/
theorem isZero_of_hasStandardFiltration_empty {Z : X → C} {N : C}
    (h : HasStandardFiltration Z ∅ N) : IsZero N := by
  induction h with
  | zero N hN => exact hN
  | extension T ν _ hν => simp at hν

end CategoryTheory.Abelian
