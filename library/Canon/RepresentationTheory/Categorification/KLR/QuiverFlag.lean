import Canon.RepresentationTheory.Categorification.KLR.TwoCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section

universe u

namespace Grassmannian

variable (k : Type u) [CommRing k] (m q : ℕ)

abbrev EquivariantCohomology : Type u :=
  MvPolynomial (Fin m ⊕ Fin (q - m)) k ⧸
    (if m ≤ q then ⊥ else ⊤ : Ideal (MvPolynomial (Fin m ⊕ Fin (q - m)) k))

def tautChern (g : ℕ) : EquivariantCohomology k m q :=
  if h0 : g = 0 then 1 else if h : g ≤ m then
    Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ⟨g - 1, by omega⟩)) else 0

def quotChern (g : ℕ) : EquivariantCohomology k m q :=
  if h0 : g = 0 then 1 else if h : g ≤ q - m then
    Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr ⟨g - 1, by omega⟩)) else 0

def whitneyChern (g : ℕ) : EquivariantCohomology k m q :=
  ∑ j ∈ Finset.range (g + 1), tautChern k m q j * quotChern k m q (g - j)

def whitneyHom : MvPolynomial (Fin q) k →ₐ[k] EquivariantCohomology k m q :=
  MvPolynomial.aeval fun a => whitneyChern k m q ((a : ℕ) + 1)

end Grassmannian

namespace KLR

open CategoryTheory MvPolynomial

variable {I : Type u} [Fintype I] [DecidableEq I] {X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {C : Matrix I I ℤ} {D : C.RootDatum X Y} {S : D.SymmetrizedForm}
  {k : Type u} [CommRing k]

variable (k) in
def alphabetAlgebra (s m : I → ℕ) : Subalgebra k (MvPolynomial (I × ℕ) k) :=
  supported k {x | x.2 < s x.1} ⊓ ⨅ (π : I → Equiv.Perm ℕ) (_ : ∀ j a, m j ≤ a → π j a = a),
    AlgHom.equalizer (rename fun x : I × ℕ => (x.1, π x.1 x.2)) (AlgHom.id k _)

def thetaFactor (P : QParameters S k) {i j : I} (h : i ≠ j) {A : Type*} [CommRing A]
    [Algebra k A] (a : A) : PowerSeries A :=
  ∑ n ∈ (P.Q j i).support, PowerSeries.C (algebraMap k A
    (↑(P.isUnit_leading i j h).unit⁻¹ * (P.Q j i).coeff n) * a ^ n 0 *
      (-1) ^ ((-C i j).toNat - n 1)) * PowerSeries.X ^ ((-C i j).toNat - n 1)

def xiSeries (P : QParameters S k) (i : I) (m : I → ℕ) : PowerSeries (MvPolynomial (I × ℕ) k) :=
  PowerSeries.mk (fun g => (-1) ^ g * rename (fun a : Fin (m i) => (i, (a : ℕ)))
      (hsymm (Fin (m i)) k g)) *
    ∏ j : {j : I // i ≠ j}, ∏ a ∈ Finset.range (m j), thetaFactor P j.2 (MvPolynomial.X (j.1, a))

def quiverFlagIdeal (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) :
    Ideal (MvPolynomial (I × ℕ) k) :=
  Ideal.span {f | ∃ g : ℕ, D.pairing (D.simpleCoroot i) (lam - ∑ j, m j • D.simpleRoot j) +
    (m i : ℤ) < g ∧ f = PowerSeries.coeff g (xiSeries P i m)}

abbrev QuiverFlagAlgebra (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) : Type u :=
  alphabetAlgebra k m m ⧸ Ideal.comap (alphabetAlgebra k m m).val (quiverFlagIdeal P lam i m)

def QuiverFlagAlgebra.gamma (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) :
    MvPolynomial (Fin (m i) ⊕
      Fin (D.pairing (D.simpleCoroot i) (lam - ∑ j, m j • D.simpleRoot j) + m i).toNat) k →ₐ[k]
      QuiverFlagAlgebra P lam i m :=
  have hX : ∀ j a, a < m j → MvPolynomial.X (j, a) ∈ supported k {x : I × ℕ | x.2 < m x.1} :=
    fun j a ha => by
      rw [supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨(j, a), ha, rfl⟩
  have hsupp : ∀ p : MvPolynomial (Fin (m i)) k,
      rename (fun a : Fin (m i) => (i, (a : ℕ))) p ∈ supported k {x : I × ℕ | x.2 < m x.1} :=
    fun p => mem_supported.2 fun x hx => by
      classical
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ p hx)
      exact a.2
  have hinv : ∀ (π : I → Equiv.Perm ℕ), (∀ j a, m j ≤ a → π j a = a) →
      ∀ p : MvPolynomial (Fin (m i)) k, p.IsSymmetric →
        rename (fun x : I × ℕ => (x.1, π x.1 x.2)) (rename (fun a : Fin (m i) => (i, (a : ℕ))) p) =
          rename (fun a : Fin (m i) => (i, (a : ℕ))) p := by
    intro π hπ p hp
    have h1 : ∀ a, a < m i → π i a < m i := fun a ha => by
      by_contra h
      have := (π i).injective (hπ i _ (not_lt.1 h))
      omega
    have h2 : ∀ a, a < m i → (π i).symm a < m i := fun a ha => by
      by_contra h
      have := hπ i _ (not_lt.1 h)
      rw [Equiv.apply_symm_apply] at this
      omega
    let τ : Equiv.Perm (Fin (m i)) :=
      { toFun := fun a => ⟨π i a, h1 a a.2⟩, invFun := fun a => ⟨(π i).symm a, h2 a a.2⟩,
        left_inv := fun a => Fin.ext ((π i).symm_apply_apply a),
        right_inv := fun a => Fin.ext ((π i).apply_symm_apply a) }
    rw [rename_rename]
    conv_rhs => rw [← hp τ, rename_rename]
    rfl
  have hxi : ∀ g, PowerSeries.coeff g (xiSeries P i m) ∈ alphabetAlgebra k m m := by
    intro g
    have hrange : ∀ (T : Subalgebra k (MvPolynomial (I × ℕ) k))
        (F : PowerSeries (MvPolynomial (I × ℕ) k)),
        F ∈ (PowerSeries.map T.val.toRingHom).range ↔ ∀ g, PowerSeries.coeff g F ∈ T := by
      intro T F
      constructor
      · rintro ⟨F', rfl⟩ g
        rw [PowerSeries.coeff_map]
        exact (PowerSeries.coeff g F').2
      · intro hF
        exact ⟨PowerSeries.mk fun g => ⟨_, hF g⟩, PowerSeries.ext fun g => by
          rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; rfl⟩
    have htheta : ∀ (j : {j : I // i ≠ j}) (a : MvPolynomial (I × ℕ) k)
        (T : Subalgebra k (MvPolynomial (I × ℕ) k)), a ∈ T →
        thetaFactor P j.2 a ∈ (PowerSeries.map T.val.toRingHom).range := by
      intro j a T ha
      refine (hrange T _).2 fun g => ?_
      simp only [thetaFactor, map_sum, PowerSeries.coeff_C_mul_X_pow]
      refine T.sum_mem fun n _ => ?_
      split_ifs
      · exact T.mul_mem (T.mul_mem (T.algebraMap_mem _) (T.pow_mem ha _)) (T.pow_mem
          (T.neg_mem T.one_mem) _)
      · exact T.zero_mem
    have hmk : ∀ T : Subalgebra k (MvPolynomial (I × ℕ) k),
        (∀ p : MvPolynomial (Fin (m i)) k, p.IsSymmetric →
          rename (fun a : Fin (m i) => (i, (a : ℕ))) p ∈ T) →
        (PowerSeries.mk fun g => (-1) ^ g * rename (fun a : Fin (m i) => (i, (a : ℕ)))
          (hsymm (Fin (m i)) k g)) ∈ (PowerSeries.map T.val.toRingHom).range := fun T hT =>
      (hrange T _).2 fun g => by
        rw [PowerSeries.coeff_mk]
        exact T.mul_mem (T.pow_mem (T.neg_mem T.one_mem) _) (hT _ (hsymm_isSymmetric _ _ _))
    refine Algebra.mem_inf.2 ⟨(hrange _ _).1 ?_ g, Algebra.mem_iInf.2 fun π =>
      Algebra.mem_iInf.2 fun hπ => ?_⟩
    · exact Subring.mul_mem _ (hmk _ fun p _ => hsupp p) (Subring.prod_mem _ fun j _ =>
        Subring.prod_mem _ fun a ha => htheta j _ _ (hX _ _ (Finset.mem_range.1 ha)))
    · rw [AlgHom.mem_equalizer, AlgHom.id_apply]
      have hmap : ∀ (j : {j : I // i ≠ j}) (a : MvPolynomial (I × ℕ) k),
          PowerSeries.map (rename fun x : I × ℕ => (x.1, π x.1 x.2)).toRingHom
            (thetaFactor P j.2 a) =
            thetaFactor P j.2 (rename (fun x : I × ℕ => (x.1, π x.1 x.2)) a) := by
        intro j a
        simp only [thetaFactor, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
        congr 2
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
          AlgHom.commutes]
      have hΞ : PowerSeries.map (rename fun x : I × ℕ => (x.1, π x.1 x.2)).toRingHom
          (xiSeries P i m) = xiSeries P i m := by
        rw [xiSeries, map_mul, map_prod]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
        · exact PowerSeries.ext fun g => by
            rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg,
              map_one, hinv π hπ _ (hsymm_isSymmetric _ _ _)]
        · rw [map_prod]
          simp only [hmap, rename_X]
          refine (π j).prod_comp (Finset.range (m j))
            (fun a => thetaFactor P j.2 (MvPolynomial.X (j.1, a))) fun a ha => ?_
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra h
          exact ha (hπ j a (not_lt.1 h))
      have := congrArg (PowerSeries.coeff g) hΞ
      rwa [PowerSeries.coeff_map] at this
  (Ideal.Quotient.mkₐ k _).comp (aeval (R := k) (S₁ := alphabetAlgebra k m m) (Sum.elim
    (fun a => ⟨rename (fun b : Fin (m i) => (i, (b : ℕ))) (esymm (Fin (m i)) k (a + 1)),
      Algebra.mem_inf.2 ⟨hsupp _, Algebra.mem_iInf.2 fun π => Algebra.mem_iInf.2 fun hπ => by
        rw [AlgHom.mem_equalizer, AlgHom.id_apply, hinv π hπ _ (esymm_isSymmetric _ _ _)]⟩⟩)
    (fun b => ⟨PowerSeries.coeff ((b : ℕ) + 1) (xiSeries P i m), hxi _⟩)))

abbrev QuiverFlagCategory (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) : Type (u + 1) :=
  ModuleCat.{u} (QuiverFlagAlgebra P lam i m)

abbrev QuiverFlagBimodule (P : QParameters S k) (lam : X) (i : I) (m m' : I → ℕ) : Type u :=
  alphabetAlgebra k (m ⊔ m') (m ⊓ m') ⧸ Ideal.comap (alphabetAlgebra k (m ⊔ m') (m ⊓ m')).val
    (quiverFlagIdeal P lam i m ⊔ quiverFlagIdeal P lam i m')

def QuiverFlagBimodule.actionHom (P : QParameters S k) (lam : X) (i : I) {m₀ m m' : I → ℕ}
    (hs : m₀ ≤ m ⊔ m') (hm : m ⊓ m' ≤ m₀)
    (hJ : quiverFlagIdeal P lam i m₀ ≤ quiverFlagIdeal P lam i m ⊔ quiverFlagIdeal P lam i m') :
    QuiverFlagAlgebra P lam i m₀ →+* QuiverFlagBimodule P lam i m m' :=
  Ideal.quotientMap _ (Subalgebra.inclusion fun _ hf =>
      Algebra.mem_inf.2 ⟨supported_mono (show {x : I × ℕ | x.2 < m₀ x.1} ⊆
          {x | x.2 < (m ⊔ m') x.1} from fun x hx => lt_of_lt_of_le hx (hs x.1))
          (Algebra.mem_inf.1 hf).1,
        Algebra.mem_iInf.2 fun π => Algebra.mem_iInf.2 fun hπ =>
          Algebra.mem_iInf.1 (Algebra.mem_iInf.1 (Algebra.mem_inf.1 hf).2 π)
            fun j a ha => hπ j a ((hm j).trans ha)⟩).toRingHom
    fun _ ha => hJ ha

def quiverFlagFunctor (P : QParameters S k) (lam : X) (i : I) (m m' : I → ℕ) :
    QuiverFlagCategory P lam i m ⥤ QuiverFlagCategory P lam i m' :=
  let f := QuiverFlagBimodule.actionHom P lam i (m₀ := m) (m := m) (m' := m') le_sup_left
    inf_le_left le_sup_left
  let g := QuiverFlagBimodule.actionHom P lam i (m₀ := m') (m := m) (m' := m') le_sup_right
    inf_le_right le_sup_right
  ModuleCat.extendScalars.{u, u, u} (R := QuiverFlagAlgebra P lam i m)
    (S := QuiverFlagBimodule P lam i m m') f ⋙ ModuleCat.restrictScalars.{u, u, u} g

abbrev QuiverFlagBimoduleF (P : QParameters S k) (lam : X) (i j : I) (m : I → ℕ) : Type u :=
  QuiverFlagBimodule P lam i m (m + Pi.single j 1)

abbrev QuiverFlagBimoduleE (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) : Type u :=
  QuiverFlagBimodule P lam i (m + Pi.single i 1) m

abbrev quiverFlagF (P : QParameters S k) (lam : X) (i j : I) (m : I → ℕ) :
    QuiverFlagCategory P lam i m ⥤ QuiverFlagCategory P lam i (m + Pi.single j 1) :=
  quiverFlagFunctor P lam i m (m + Pi.single j 1)

abbrev quiverFlagE (P : QParameters S k) (lam : X) (i : I) (m : I → ℕ) :
    QuiverFlagCategory P lam i (m + Pi.single i 1) ⥤ QuiverFlagCategory P lam i m :=
  quiverFlagFunctor P lam i (m + Pi.single i 1) m

/-- The variable `p_{j,a+1}` of colour `j` in the bimodule between the weights `λ - Σ m_l α_l` and
`λ - Σ m'_l α_l`. The conditions on `a` say that it is a letter of colour `j` which one of the two
weights has and the other has not. For `F_j`, where `m' = m + δ_j`, this is the new variable
`p_{j,m_j+1}`, for every colour `j`; for `E_i`, where `m = m' + δ_i`, it is the last variable
of colour `i` of the weight that `E_i` starts from. The colour `i` is the one at which the quiver
flag category is built.
See more: Webster, *Knot invariants and higher representation theory*, (3.17) for the colour `i`; for
the other colours condition (2) of §3.2.2, by which they act as in the polynomial
representation. -/
def quiverFlagDot (P : QParameters S k) (lam : X) (i j : I) (m m' : I → ℕ) (a : ℕ)
    (hs : a < (m ⊔ m') j) (hm : (m ⊓ m') j ≤ a) : QuiverFlagBimodule P lam i m m' :=
  Ideal.Quotient.mk _ ⟨MvPolynomial.X (j, a), Algebra.mem_inf.2 ⟨by
      rw [supported_eq_adjoin_X]; exact Algebra.subset_adjoin ⟨(j, a), hs, rfl⟩,
    Algebra.mem_iInf.2 fun π => Algebra.mem_iInf.2 fun hπ => by
      simp only [AlgHom.mem_equalizer, rename_X, AlgHom.id_apply, hπ j a hm]⟩⟩

/-- The dot of colour `j` as a natural transformation of the functor of a bimodule:
multiplication by `quiverFlagDot`. On `F_j` it is the dot of `F_j`, for every colour `j`, and on
`E_i` it is the dot of `E_i`.
See more: Webster, *Knot invariants and higher representation theory*, (3.17) and condition (2) of
§3.2.2. -/
def quiverFlagDotNatTrans (P : QParameters S k) (lam : X) (i j : I) (m m' : I → ℕ) (a : ℕ)
    (hs : a < (m ⊔ m') j) (hm : (m ⊓ m') j ≤ a) :
    quiverFlagFunctor P lam i m m' ⟶ quiverFlagFunctor P lam i m m' := by
  dsimp only [quiverFlagFunctor]
  exact Functor.whiskerLeft _
    { app := fun N => (ModuleCat.restrictScalars.{u, u, u} _).map
        (ModuleCat.ofHom (LinearMap.lsmul (QuiverFlagBimodule P lam i m m') N
          (quiverFlagDot P lam i j m m' a hs hm)))
      naturality := fun _ _ φ => by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun x => (φ.hom.map_smul _ x).symm)) }

end KLR
