import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CupI
import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology
import Mathlib.Algebra.Module.ZMod

/-!
# The second Steenrod square

On a cocycle `x` of degree `m` the second Steenrod square is the cup-`(m - 2)` product `x ⌣ x`,
written with Steenrod's formula in the form that indexes its terms by the sets of vertices left
out of a simplex. The Leibniz rule of these products makes it a linear map on cohomology.
-/

noncomputable section

open Finset

namespace Canon

namespace LinkHomology

variable {X : Type} [TopologicalSpace X] {m n p q : ℕ}

theorem valueOnFace_face (f : SingularSimplex X p → ZMod 2) (σ : SingularSimplex X (n + 1))
    (j : Fin (n + 2)) (A : Finset (Fin (n + 1))) :
    valueOnFace f (σ.face j) A = valueOnFace f σ (insert j (A.map j.succAboveEmb)) := by
  have hc : (insert j (A.map j.succAboveEmb))ᶜ = Aᶜ.map j.succAboveEmb := by
    ext w
    rcases eq_or_ne w j with rfl | hw
    · simp [Fin.succAbove_ne]
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
      simp [hw]
  unfold valueOnFace
  by_cases h : Aᶜ.card = p + 1
  · have h' : (insert j (A.map j.succAboveEmb))ᶜ.card = p + 1 := by rw [hc, card_map, h]
    rw [dif_pos h, dif_pos h']
    refine congrArg f (ContinuousMap.ext fun t => ?_)
    have he : ((insert j (A.map j.succAboveEmb))ᶜ.orderEmbOfFin h' : Fin (p + 1) → Fin (n + 2)) =
        j.succAbove ∘ Aᶜ.orderEmbOfFin h :=
      ((orderEmbOfFin_unique h' (fun x => by
        rw [hc]; exact mem_map_of_mem j.succAboveEmb (orderEmbOfFin_mem Aᶜ h x))
        ((Fin.strictMono_succAbove j).comp (OrderEmbedding.strictMono _)))).symm
    simp only [SingularSimplex.face, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [he, stdSimplex.map_comp_apply]
  · rw [dif_neg h, dif_neg (by rw [hc, card_map]; exact h)]

theorem valueOnFace_coboundary (f : SingularSimplex X p → ZMod 2) (σ : SingularSimplex X n)
    (A : Finset (Fin (n + 1))) :
    valueOnFace (modTwoCoboundary X p f) σ A = ∑ j ∈ Aᶜ, valueOnFace f σ (insert j A) := by
  by_cases h : Aᶜ.card = p + 2
  · rw [valueOnFace, dif_pos h, modTwoCoboundary_apply]
    refine sum_bij (fun i _ => Aᶜ.orderEmbOfFin h i) (fun i _ => orderEmbOfFin_mem _ h i)
      (fun i _ i' _ e => (Aᶜ.orderEmbOfFin h).injective e) (fun j hj => ?_) (fun i _ => ?_)
    · obtain ⟨i, hi⟩ : j ∈ Set.range (Aᶜ.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]; exact hj
      exact ⟨i, mem_univ _, hi⟩
    · have hc : (insert (Aᶜ.orderEmbOfFin h i) A)ᶜ = Aᶜ.erase (Aᶜ.orderEmbOfFin h i) := by
        rw [compl_insert]
      have h' : (insert (Aᶜ.orderEmbOfFin h i) A)ᶜ.card = p + 1 := by
        rw [hc, card_erase_of_mem (orderEmbOfFin_mem _ h i), h]
        rfl
      rw [valueOnFace, dif_pos h']
      refine congrArg f (ContinuousMap.ext fun t => ?_)
      have he : ((insert (Aᶜ.orderEmbOfFin h i) A)ᶜ.orderEmbOfFin h' : Fin (p + 1) → Fin (n + 1)) =
          Aᶜ.orderEmbOfFin h ∘ i.succAbove :=
        (orderEmbOfFin_unique h' (fun x => by
          rw [hc, mem_erase]
          exact ⟨fun e => Fin.succAbove_ne i x ((Aᶜ.orderEmbOfFin h).injective e),
            orderEmbOfFin_mem Aᶜ h _⟩)
          ((OrderEmbedding.strictMono _).comp (Fin.strictMono_succAbove i))).symm
      simp only [SingularSimplex.face, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [he, stdSimplex.map_comp_apply]
  · rw [valueOnFace, dif_neg h]
    refine (sum_eq_zero fun j hj => dif_neg fun h' => h ?_).symm
    rw [compl_insert, card_erase_of_mem hj] at h'
    have := card_pos.2 ⟨j, hj⟩
    omega

/-- The Leibniz rule. -/
theorem coboundary_cupOmitting (k : ℕ) (f : SingularSimplex X p → ZMod 2)
    (g : SingularSimplex X q → ZMod 2) (n : ℕ) :
    modTwoCoboundary X n (cupOmitting k f g n) =
      cupOmitting (k + 1) (modTwoCoboundary X p f) g (n + 1) +
        cupOmitting (k + 1) f (modTwoCoboundary X q g) (n + 1) +
        cupOmitting (k + 2) f g (n + 1) + cupOmitting (k + 2) g f (n + 1) := by
  funext σ
  have hF : valueOnFace (modTwoCoboundary X p f) σ =
      fun A => ∑ j ∈ Aᶜ, valueOnFace f σ (insert j A) := funext (valueOnFace_coboundary f σ)
  have hG : valueOnFace (modTwoCoboundary X q g) σ =
      fun A => ∑ j ∈ Aᶜ, valueOnFace g σ (insert j A) := funext (valueOnFace_coboundary g σ)
  simp only [modTwoCoboundary_apply, cupOmitting, Pi.add_apply, hF, hG,
    funext (valueOnFace_face f σ _), funext (valueOnFace_face g σ _)]
  exact CupI.leibniz k (valueOnFace f σ) (valueOnFace g σ)

theorem cupOmitting_add_left (k : ℕ) (f f' : SingularSimplex X p → ZMod 2)
    (g : SingularSimplex X q → ZMod 2) :
    cupOmitting k (f + f') g n = cupOmitting k f g n + cupOmitting k f' g n := by
  funext σ
  simp only [cupOmitting, CupI.pairSum, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  unfold valueOnFace
  split_ifs <;> simp [add_mul]

theorem cupOmitting_add_right (k : ℕ) (f : SingularSimplex X p → ZMod 2)
    (g g' : SingularSimplex X q → ZMod 2) :
    cupOmitting k f (g + g') n = cupOmitting k f g n + cupOmitting k f g' n := by
  funext σ
  simp only [cupOmitting, CupI.pairSum, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  unfold valueOnFace
  split_ifs <;> simp [mul_add]

theorem cupOmitting_zero_left (k : ℕ) (g : SingularSimplex X q → ZMod 2) :
    cupOmitting k (0 : SingularSimplex X p → ZMod 2) g n = 0 := by
  funext σ
  simp [cupOmitting, CupI.pairSum, valueOnFace]

theorem cupOmitting_zero_right (k : ℕ) (f : SingularSimplex X p → ZMod 2) :
    cupOmitting k f (0 : SingularSimplex X q → ZMod 2) n = 0 := by
  funext σ
  simp [cupOmitting, CupI.pairSum, valueOnFace]

variable {x₀ : X}

theorem cupOmitting_mem_basedCochains (k : ℕ) {f : SingularSimplex X p → ZMod 2}
    (hf : f ∈ basedCochains X x₀ p) (g : SingularSimplex X q → ZMod 2) :
    cupOmitting k f g n ∈ basedCochains X x₀ n := by
  rw [mem_basedCochains, cupOmitting, CupI.pairSum]
  refine sum_eq_zero fun U _ => mul_eq_zero_of_left ?_ _
  unfold valueOnFace
  split_ifs
  · exact hf
  · rfl

theorem cupOmitting_self_mem_cocycles (k n : ℕ) {f : SingularSimplex X m → ZMod 2}
    (hf : f ∈ modTwoCocycles X x₀ m) :
    cupOmitting k f f n ∈ modTwoCocycles X x₀ n := by
  refine ⟨cupOmitting_mem_basedCochains k hf.1 f, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, coboundary_cupOmitting,
    LinearMap.mem_ker.1 hf.2, cupOmitting_zero_left, cupOmitting_zero_right,
    add_assoc, ZModModule.add_self]
  simp [ZModModule.add_self]

/-- The cup-`i` product of a cocycle with itself is a cocycle. -/
theorem cupProductModTwo_self_mem_cocycles (i : ℤ) (n : ℕ) {f : SingularSimplex X m → ZMod 2}
    (hf : f ∈ modTwoCocycles X x₀ m) :
    cupProductModTwo i f f n ∈ modTwoCocycles X x₀ n := by
  unfold cupProductModTwo
  split_ifs
  · exact cupOmitting_self_mem_cocycles _ n hf
  · exact zero_mem _

/-- The class of the cup-`(m - 2)` product `x ⌣ x` in degree `m + 2`, for cocycles `x` of degree
`m`, as an additive map. -/
def squareClassHom (X : Type) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    modTwoCocycles X x₀ m →+ (modTwoCocycles X x₀ (m + 2) ⧸
      (modTwoCoboundaries X x₀ (m + 2)).comap (modTwoCocycles X x₀ (m + 2)).subtype) :=
  AddMonoidHom.mk' (fun x => Submodule.Quotient.mk
      ⟨_, cupProductModTwo_self_mem_cocycles ((m : ℤ) - 2) (m + 2) x.2⟩)
    fun x y => by
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
      refine ⟨cupOmitting 2 x.1 y.1 (m + 1), cupOmitting_mem_basedCochains 2 x.2.1 _, ?_⟩
      simp only [Submodule.coe_subtype, Submodule.coe_add, Submodule.coe_sub]
      rw [cupProductModTwo_eq_cupOmitting (k := 4) (by push_cast; ring),
        cupProductModTwo_eq_cupOmitting (k := 4) (by push_cast; ring),
        cupProductModTwo_eq_cupOmitting (k := 4) (by push_cast; ring),
        coboundary_cupOmitting, LinearMap.mem_ker.1 x.2.2, LinearMap.mem_ker.1 y.2.2,
        cupOmitting_zero_left, cupOmitting_zero_right, cupOmitting_add_left,
        cupOmitting_add_right, cupOmitting_add_right]
      abel

theorem squareClassHom_coboundary (x : modTwoCocycles X x₀ m)
    (hx : x.1 ∈ modTwoCoboundaries X x₀ m) : squareClassHom X x₀ m x = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show cupProductModTwo ((m : ℤ) - 2) x.1 x.1 (m + 2) ∈ modTwoCoboundaries X x₀ (m + 2)
  rw [cupProductModTwo_eq_cupOmitting (k := 4) (by push_cast; ring)]
  cases m with
  | zero =>
    rw [(Submodule.mem_bot _).1 hx, cupOmitting_zero_left]
    exact zero_mem _
  | succ m =>
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨cupOmitting 3 y x.1 (m + 2) + cupOmitting 4 y y (m + 2),
      add_mem (cupOmitting_mem_basedCochains _ hy _)
        (cupOmitting_mem_basedCochains _ hy _), ?_⟩
    have h6 : ∀ z : SingularSimplex X (m + 1 + 2) → ZMod 2, z + z = 0 := ZModModule.add_self
    rw [map_add, coboundary_cupOmitting, coboundary_cupOmitting,
      LinearMap.mem_ker.1 x.2.2, cupOmitting_zero_right, hyx]
    linear_combination (norm := abel) h6 (cupOmitting 5 y x.1 (m + 1 + 2)) +
      h6 (cupOmitting 5 x.1 y (m + 1 + 2)) + h6 (cupOmitting 6 y y (m + 1 + 2))

/-- The second Steenrod square `Sq² : H̃^m(X; ℤ/2) → H̃^(m+2)(X; ℤ/2)` in a degree `m ≥ 0`: the
class of `x` goes to that of `x ⌣_(m-2) x`. -/
def steenrodSqTwoNat (X : Type) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    (modTwoCocycles X x₀ m ⧸ (modTwoCoboundaries X x₀ m).comap (modTwoCocycles X x₀ m).subtype)
      →ₗ[ZMod 2] (modTwoCocycles X x₀ (m + 2) ⧸
        (modTwoCoboundaries X x₀ (m + 2)).comap (modTwoCocycles X x₀ (m + 2)).subtype) :=
  Submodule.liftQ _ ((squareClassHom X x₀ m).toZModLinearMap 2) fun x hx =>
    squareClassHom_coboundary x hx

/-- The second Steenrod square `Sq² : H̃^a(X; ℤ/2) → H̃^b(X; ℤ/2)` of a based space, `b = a + 2`:
on the class of a cocycle `x` it is the class of the cup-`(a - 2)` product `x ⌣ x`.


-/
def steenrodSqTwo (X : Type) [TopologicalSpace X] (x₀ : X) {a b : ℤ} (h : b = a + 2) :
    reducedCohomologyModTwo X x₀ a →ₗ[ZMod 2] reducedCohomologyModTwo X x₀ b := by
  subst h
  exact match a with
    | .ofNat m => steenrodSqTwoNat X x₀ m
    | .negSucc _ => 0

namespace DesuspendedSpace

/-- The second Steenrod square on the cohomology modulo two of a formal desuspension: that of the
based space in the shifted degree.

-/
def steenrodSqTwo (P : DesuspendedSpace) (i : ℤ) :
    P.cohomologyModTwo i →ₗ[ZMod 2] P.cohomologyModTwo (i + 2) :=
  LinkHomology.steenrodSqTwo P.space P.base (add_right_comm i 2 P.shift)

end DesuspendedSpace

end LinkHomology

end Canon

end
