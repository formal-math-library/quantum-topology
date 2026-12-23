/-
Tests for actions up to inner automorphisms and their obstructions.
-/
import Canon.Published.GroupTheory.ActionUpToInner
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# Tests for actions up to inner automorphisms and their obstructions

* An action up to inner automorphisms with all `u g h = 1` is an action. For given automorphisms
  `α g` there are elements `u g h` if and only if the `α g` are multiplicative up to inner
  automorphisms. On a commutative group only actions are actions up to inner automorphisms.
* An action up to inner automorphisms has exactly one obstruction, and it is a 3-cocycle. When the
  automorphisms are trivial and the group is commutative, it is the coboundary of `u`.
* Group extensions: representatives in an extension of `G` by `N` act on `N` up to inner
  automorphisms, with the obstruction `1`, and every action up to inner automorphisms with the
  obstruction `1` comes from an extension in this way.
* The dihedral group of order sixteen has an outer automorphism whose square is inner and that does
  not come from an extension of the group of order two: the obstruction is not trivial for any
  choice of the elements `u g h`.
-/

namespace Published.GroupTheory.ActionUpToInnerSanity

open DihedralGroup

universe v w

variable {G : Type v} {N : Type w} [Group G] [Group N]

/-- With all `u g h = 1` an action up to inner automorphisms is an action. -/
theorem isActionUpToInner_one_iff (α : G → MulAut N) :
    IsActionUpToInner α (fun _ _ => 1) ↔ ∃ φ : G →* MulAut N, ∀ g, φ g = α g := by
  constructor
  · intro h
    exact ⟨MonoidHom.mk' α fun g k => by simpa using (h g k).symm, fun _ => rfl⟩
  · rintro ⟨φ, hφ⟩ g k
    simp [← hφ]

/-- For automorphisms `α g` there are elements `u g h` that make an action up to inner automorphisms
if and only if `α` is multiplicative up to inner automorphisms. -/
theorem exists_isActionUpToInner_iff (α : G → MulAut N) :
    (∃ u, IsActionUpToInner α u) ↔
      ∀ g h, α g * α h * (α (g * h))⁻¹ ∈ (MulAut.conj : N →* MulAut N).range := by
  constructor
  · rintro ⟨u, hu⟩ g h
    exact ⟨u g h, by rw [hu g h, mul_inv_cancel_right]⟩
  · intro h
    choose u hu using h
    exact ⟨u, fun g k => by rw [hu g k, inv_mul_cancel_right]⟩

/-- On a commutative group only actions are actions up to inner automorphisms. -/
theorem isActionUpToInner_commGroup {A : Type*} [CommGroup A] (α : G → MulAut A)
    (u : G → G → A) : IsActionUpToInner α u ↔ ∀ g h, α (g * h) = α g * α h := by
  have hc : ∀ a : A, MulAut.conj a = 1 := fun a => by
    ext x
    simp
  simp only [IsActionUpToInner, hc, one_mul, eq_comm]

/-- For trivial automorphisms of a commutative group the obstruction is the coboundary of `u`. -/
theorem isObstruction_commGroup {A : Type*} [CommGroup A] (u : G → G → A)
    (c : G → G → G → Subgroup.center A) :
    IsObstruction (fun _ => 1) u c ↔
      ∀ g h k, (c g h k : A) = u g h * u (g * h) k / (u h k * u g (h * k)) := by
  simp only [IsObstruction, MulAut.one_apply, eq_div_iff_mul_eq', eq_comm]

/-- The conjugations with arbitrary elements `w g` are an action up to inner automorphisms with the
obstruction `1`. -/
theorem conj_family (w : G → N) :
    IsActionUpToInner (fun g => MulAut.conj (w g)) (fun g h => w g * w h * (w (g * h))⁻¹) ∧
      IsObstruction (fun g => MulAut.conj (w g)) (fun g h => w g * w h * (w (g * h))⁻¹) 1 := by
  constructor
  · intro g h
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  · intro g h k
    simp only [Pi.one_apply, OneMemClass.coe_one, one_mul, MulAut.conj_apply]
    rw [mul_assoc g h k]
    group

/-- A conjugation followed by an automorphism. -/
theorem mul_conj (a : MulAut N) (x : N) : a * MulAut.conj x = MulAut.conj (a x) * a := by
  ext y
  simp

/-- The two ways to compare a composite of three of the automorphisms with the automorphism of the
product. -/
theorem mul_mul_eq {α : G → MulAut N} {u : G → G → N} (hu : IsActionUpToInner α u) (g h k : G) :
    α g * α h * α k = MulAut.conj (u g h * u (g * h) k) * α (g * h * k) ∧
      α g * α h * α k = MulAut.conj (α g (u h k) * u g (h * k)) * α (g * h * k) := by
  constructor
  · rw [hu g h, mul_assoc, hu (g * h) k, map_mul, ← mul_assoc]
  · rw [mul_assoc, hu h k, ← mul_assoc, mul_conj, mul_assoc, hu g (h * k), map_mul, ← mul_assoc,
      mul_assoc g]

/-- Elements with the same conjugation differ by an element of the centre. -/
theorem mul_inv_mem_center {a b : N} (h : MulAut.conj a = MulAut.conj b) :
    a * b⁻¹ ∈ Subgroup.center N := by
  have h1 : MulAut.conj (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  exact Subgroup.mem_center_iff.2 fun x =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h1 x)).symm

/-- **Existence and uniqueness**: an action up to inner automorphisms has exactly one
obstruction. -/
theorem existsUnique_isObstruction {α : G → MulAut N} {u : G → G → N}
    (hu : IsActionUpToInner α u) : ∃! c, IsObstruction α u c := by
  refine ⟨fun g h k => ⟨u g h * u (g * h) k * (α g (u h k) * u g (h * k))⁻¹, mul_inv_mem_center
    (mul_right_cancel ((mul_mul_eq hu g h k).1.symm.trans (mul_mul_eq hu g h k).2))⟩,
    fun g h k => (inv_mul_cancel_right _ _).symm, fun c hc => ?_⟩
  funext g h k
  exact Subtype.ext (eq_mul_inv_of_mul_eq (hc g h k).symm)

/-- **The obstruction is a 3-cocycle** for the action of `G` on the centre of `N`. -/
theorem isObstruction_cocycle {α : G → MulAut N} {u : G → G → N} {c : G → G → G → Subgroup.center N}
    (hu : IsActionUpToInner α u) (hc : IsObstruction α u c) (g h k l : G) :
    α g (c h k l) * c g (h * k) l * c g h k = c (g * h) k l * c g h (k * l) := by
  have hz : ∀ (z : Subgroup.center N) (x : N), x * z = z * x := fun z x =>
    Subgroup.mem_center_iff.1 z.2 x
  have hα : u g h * α (g * h) (u k l) = α g (α h (u k l)) * u g h :=
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (hu g h) (u k l)).symm)
  have h1 : u g h * u (g * h) k * u (g * h * k) l =
      α g (c h k l) * c g (h * k) l * c g h k *
        (α g (α h (u k l)) * α g (u h (k * l)) * u g (h * k * l)) := by
    have h2 : α g (c h k l) * (α g (α h (u k l)) * α g (u h (k * l))) =
        α g (u h k) * α g (u (h * k) l) := by
      rw [← map_mul, ← map_mul, ← map_mul, hc h k l]
    have h3 := hc g (h * k) l
    rw [← mul_assoc g] at h3
    calc u g h * u (g * h) k * u (g * h * k) l
        = c g h k * α g (u h k) * (u g (h * k) * u (g * h * k) l) := by rw [hc g h k]; group
      _ = c g h k * (α g (u h k) * c g (h * k) l) * (α g (u (h * k) l) * u g (h * k * l)) := by
          rw [h3]; group
      _ = c g h k * c g (h * k) l * (α g (u h k) * α g (u (h * k) l)) * u g (h * k * l) := by
          rw [hz]; group
      _ = (c g h k * c g (h * k) l * α g (c h k l)) *
            (α g (α h (u k l)) * α g (u h (k * l)) * u g (h * k * l)) := by rw [← h2]; group
      _ = _ := by rw [mul_assoc (c g h k : N), ← hz (c g h k), ← hz (c g (h * k) l)]
  have h4 : u g h * u (g * h) k * u (g * h * k) l =
      c (g * h) k l * c g h (k * l) *
        (α g (α h (u k l)) * α g (u h (k * l)) * u g (h * k * l)) := by
    have h5 := hc g h (k * l)
    rw [← mul_assoc h] at h5
    calc u g h * u (g * h) k * u (g * h * k) l
        = u g h * c (g * h) k l * (α (g * h) (u k l) * u (g * h) (k * l)) := by
          rw [mul_assoc, hc (g * h) k l, mul_assoc]
      _ = c (g * h) k l * (u g h * α (g * h) (u k l)) * u (g * h) (k * l) := by rw [hz]; group
      _ = c (g * h) k l * (α g (α h (u k l)) * (u g h * u (g * h) (k * l))) := by
          rw [hα]; group
      _ = c (g * h) k l * (α g (α h (u k l)) * c g h (k * l)) *
            (α g (u h (k * l)) * u g (h * k * l)) := by rw [h5]; group
      _ = _ := by rw [hz]; group
  exact mul_right_cancel (h1.symm.trans h4)

/-- **Representatives in a group extension** of `G` by `N` act on `N` up to inner automorphisms, and
the obstruction is `1`. -/
theorem groupExtension {E : Type*} [Group E] (S : GroupExtension N E G) (σ : G → E)
    (u : G → G → N) (hu : ∀ g h, S.inl (u g h) = σ g * σ h * (σ (g * h))⁻¹) :
    IsActionUpToInner (fun g => S.conjAct (σ g)) u ∧
      IsObstruction (fun g => S.conjAct (σ g)) u 1 := by
  constructor
  · intro g h
    ext n
    apply S.inl_injective
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, S.inl_conjAct_comm, hu]
    group
  · intro g h k
    apply S.inl_injective
    simp only [Pi.one_apply, OneMemClass.coe_one, one_mul, map_mul, S.inl_conjAct_comm, hu]
    rw [mul_assoc g h k]
    group

/-- The pairs of an element of `N` and an element of `G`, on which an action up to inner
automorphisms with the obstruction `1` defines a group structure. -/
structure TwistedProduct (α : G → MulAut N) (u : G → G → N) where
  /-- The factor in `N`. -/
  left : N
  /-- The factor in `G`. -/
  right : G

/-- **An action up to inner automorphisms with the obstruction `1` comes from a group extension**:
there are an extension of `G` by `N` and representatives of the elements of `G` in it that act on
`N` by the given automorphisms and whose products differ by the given elements of `N`. -/
theorem exists_groupExtension {α : G → MulAut N} {u : G → G → N} (hu : IsActionUpToInner α u)
    (hc : IsObstruction α u 1) :
    ∃ (E : Type (max v w)) (_ : Group E) (S : GroupExtension N E G) (σ : G → E),
      (∀ g, S.rightHom (σ g) = g) ∧ (∀ g, S.conjAct (σ g) = α g) ∧
        ∀ g h, σ g * σ h = S.inl (u g h) * σ (g * h) := by
  have hα : ∀ (g h : G) (x : N), u g h * α (g * h) x = α g (α h x) * u g h := fun g h x =>
    mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (hu g h) x).symm
  have hc' : ∀ g h k, u g h * u (g * h) k = α g (u h k) * u g (h * k) := fun g h k => by
    simpa using hc g h k
  have h1 : ∀ x, α 1 x = u 1 1 * x * (u 1 1)⁻¹ := fun x => by
    have h := DFunLike.congr_fun (hu 1 1) ((α 1)⁻¹ x)
    simpa using h
  have hl : ∀ g, u 1 g = u 1 1 := fun g => by
    have h := hc' 1 1 g
    rw [one_mul, one_mul, h1, mul_left_inj] at h
    have h' : u 1 1 * 1 = u 1 1 * (u 1 g * (u 1 1)⁻¹) := by rw [mul_one, ← mul_assoc, ← h]
    exact (mul_inv_eq_one.1 (mul_left_cancel h').symm)
  have hr : ∀ g, u g 1 = α g (u 1 1) := fun g => by
    have h := hc' g 1 1
    rw [mul_one, mul_one] at h
    exact mul_right_cancel h
  let : Mul (TwistedProduct α u) :=
    ⟨fun x y => ⟨x.left * α x.right y.left * u x.right y.right, x.right * y.right⟩⟩
  let : One (TwistedProduct α u) := ⟨⟨(u 1 1)⁻¹, 1⟩⟩
  let : Inv (TwistedProduct α u) :=
    ⟨fun x => ⟨(u 1 1)⁻¹ * (α x.right⁻¹ x.left * u x.right⁻¹ x.right)⁻¹, x.right⁻¹⟩⟩
  have hext : ∀ x y : TwistedProduct α u, x.left = y.left → x.right = y.right → x = y := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl
    rfl
  let : Group (TwistedProduct α u) := Group.ofLeftAxioms
    (fun x y z => hext _ _ (by
      change x.left * α x.right y.left * u x.right y.right * α (x.right * y.right) z.left *
        u (x.right * y.right) z.right = x.left * α x.right (y.left * α y.right z.left *
          u y.right z.right) * u x.right (y.right * z.right)
      rw [mul_assoc (x.left * _) (u x.right y.right), hα, ← mul_assoc, mul_assoc _ (u x.right _),
        hc', map_mul, map_mul]
      group) (mul_assoc x.right y.right z.right))
    (fun x => hext _ _ (by
      change (u 1 1)⁻¹ * α 1 x.left * u 1 x.right = x.left
      rw [h1, hl x.right]
      group) (one_mul x.right))
    (fun x => hext _ _ (by
      change (u 1 1)⁻¹ * (α x.right⁻¹ x.left * u x.right⁻¹ x.right)⁻¹ * α x.right⁻¹ x.left *
        u x.right⁻¹ x.right = (u 1 1)⁻¹
      group) (inv_mul_cancel x.right))
  let inl : N →* TwistedProduct α u := MonoidHom.mk' (fun n => ⟨n * (u 1 1)⁻¹, 1⟩)
    fun a b => hext _ _ (by
      change a * b * (u 1 1)⁻¹ = a * (u 1 1)⁻¹ * α 1 (b * (u 1 1)⁻¹) * u 1 1
      rw [h1]
      group) (one_mul 1).symm
  let right : TwistedProduct α u →* G := MonoidHom.mk' TwistedProduct.right fun _ _ => rfl
  have hinl : ∀ (n : N) (g : G), inl n * (⟨1, g⟩ : TwistedProduct α u) = ⟨n, g⟩ := fun n g =>
    hext _ _ (by
      change n * (u 1 1)⁻¹ * α 1 1 * u 1 g = n
      rw [map_one, hl g]
      group) (one_mul g)
  have hinj : Function.Injective inl := fun a b h =>
    mul_right_cancel (congrArg TwistedProduct.left h)
  let S : GroupExtension N (TwistedProduct α u) G :=
    { inl := inl
      rightHom := right
      inl_injective := hinj
      range_inl_eq_ker_rightHom := by
        ext x
        constructor
        · rintro ⟨n, rfl⟩
          rfl
        · intro hx
          exact ⟨x.left * u 1 1, hext _ _ (mul_inv_cancel_right _ _) (Eq.symm hx)⟩
      rightHom_surjective := fun g => ⟨⟨1, g⟩, rfl⟩ }
  refine ⟨TwistedProduct α u, inferInstance, S, fun g => ⟨1, g⟩, fun g => rfl, fun g => ?_,
    fun g h => ?_⟩
  · ext n
    apply S.inl_injective
    rw [S.inl_conjAct_comm, mul_inv_eq_iff_eq_mul]
    refine Eq.trans ?_ (hinl (α g n) g).symm
    refine hext _ _ ?_ (mul_one g)
    change 1 * α g (n * (u 1 1)⁻¹) * u g 1 = α g n
    rw [hr g, map_mul, map_inv]
    group
  · refine Eq.trans ?_ (hinl (u g h) (g * h)).symm
    refine hext _ _ ?_ rfl
    change 1 * α g 1 * u g h = u g h
    rw [map_one, one_mul, one_mul]

/-- The automorphism of the dihedral group of order sixteen that sends a rotation to its fifth power
and the reflection `sr i` to `sr (5 * i + 1)`. -/
def dihedralAut : MulAut (DihedralGroup 8) where
  toFun
    | r i => r (5 * i)
    | sr i => sr (5 * i + 1)
  invFun
    | r i => r (5 * i)
    | sr i => sr (5 * i + 3)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The automorphisms of the dihedral group of order sixteen, one for each of the two units of the
integers. -/
def dihedralFamily (g : ℤˣ) : MulAut (DihedralGroup 8) :=
  if g = 1 then 1 else dihedralAut

/-- **An example with an obstruction**: the square of the outer automorphism is the conjugation with
the rotation `r 1`, so that the group of order two acts up to inner automorphisms. -/
theorem isActionUpToInner_dihedral :
    IsActionUpToInner dihedralFamily (fun g h => if g = -1 ∧ h = -1 then r 1 else 1) := by
  intro g h
  ext x
  revert g h x
  decide

/-- The obstruction of the example has the value `r 4`, the central rotation. -/
theorem isObstruction_dihedral (c : ℤˣ → ℤˣ → ℤˣ → Subgroup.center (DihedralGroup 8))
    (hc : IsObstruction dihedralFamily (fun g h => if g = -1 ∧ h = -1 then r 1 else 1) c) :
    (c (-1) (-1) (-1) : DihedralGroup 8) = r 4 := by
  have h : (r 1 : DihedralGroup 8) * 1 = c (-1) (-1) (-1) * (dihedralAut (r 1) * 1) :=
    hc (-1) (-1) (-1)
  rw [eq_mul_inv_of_mul_eq h.symm]
  decide

/-- No choice of the elements `u g h` makes the obstruction of the example trivial, so that the
outer automorphism does not come from a group extension. -/
theorem not_exists_isObstruction_one :
    ¬ ∃ u, IsActionUpToInner dihedralFamily u ∧ IsObstruction dihedralFamily u 1 := by
  rintro ⟨u, hu, hc⟩
  have hc' : ∀ g h k, u g h * u (g * h) k = dihedralFamily g (u h k) * u g (h * k) :=
    fun g h k => by simpa using hc g h k
  have h1 : u 1 1 = u 1 (-1) := mul_right_cancel (hc' 1 1 (-1))
  have h2 : u (-1) 1 = dihedralAut (u 1 1) := mul_right_cancel (hc' (-1) 1 1)
  have h3 : u (-1) (-1) * u 1 (-1) = dihedralAut (u (-1) (-1)) * u (-1) 1 := hc' (-1) (-1) (-1)
  have h4 : dihedralAut (u (-1) (-1) * u 1 1) = u (-1) (-1) * u 1 1 := by
    rw [map_mul, ← h2, ← h3, h1]
  have h5 : ∀ y, u 1 1 * y * (u 1 1)⁻¹ = y := fun y => (DFunLike.congr_fun (hu 1 1) y).symm
  have h6 : ∀ y, u (-1) (-1) * u 1 1 * y * (u (-1) (-1) * u 1 1)⁻¹ =
      dihedralAut (dihedralAut y) := fun y => by
    refine Eq.trans ?_ (DFunLike.congr_fun (hu (-1) (-1)) y).symm
    change _ = u (-1) (-1) * y * (u (-1) (-1))⁻¹
    conv_rhs => rw [← h5 y]
    group
  revert h4 h6
  generalize u (-1) (-1) * u 1 1 = v
  revert v
  decide

end Published.GroupTheory.ActionUpToInnerSanity
