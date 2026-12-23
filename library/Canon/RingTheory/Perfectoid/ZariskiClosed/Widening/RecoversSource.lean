import Canon.RingTheory.Perfectoid.ZariskiClosed.Sanity


open Topology CategoryTheory TopologicalSpace
namespace ZariskiClosedSanity
attribute [local instance] isHuberRing_of_discrete


theorem isStronglyZariskiClosed_iff_isAlmostSurjective {V R S : Type*} [CommRing V] [CommRing R]
    [CommRing S] [Algebra V R] [Algebra V S] (m : Ideal V) (Rp : Subalgebra V R)
    (Sp : Subalgebra V S) (f : R →ₐ[V] S) :
    AlgHom.IsStronglyZariskiClosed m Rp Sp f ↔
      ∃ h : ∀ x ∈ Rp, f x ∈ Sp,
        ((f.comp Rp.val).codRestrict Sp fun x => h x x.2).toLinearMap.IsAlmostSurjective m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha y => ?_⟩
    obtain ⟨r, hr, e⟩ := h2 a ha y y.2
    exact ⟨⟨r, hr⟩, Subtype.ext e⟩
  · rintro ⟨h, hs⟩
    refine ⟨h, fun a ha s hs' => ?_⟩
    obtain ⟨⟨r, hr⟩, e⟩ := hs a ha ⟨s, hs'⟩
    exact ⟨r, hr, congrArg Subtype.val e⟩

def evenDiag : Subalgebra ℤ (ℤ × ℤ) where
  carrier := {x | (2 : ℤ) ∣ x.1 - x.2}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    show (2 : ℤ) ∣ a * c - b * d
    have e : a * c - b * d = a * (c - d) + d * (a - b) := by ring
    rw [e]
    exact (Dvd.dvd.mul_left h2 a).add (Dvd.dvd.mul_left h1 d)
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    show (2 : ℤ) ∣ (a + c) - (b + d)
    have e : (a + c) - (b + d) = (a - b) + (c - d) := by ring
    rw [e]
    exact h1.add h2
  algebraMap_mem' n := by
    show (2 : ℤ) ∣ (algebraMap ℤ (ℤ × ℤ) n).1 - (algebraMap ℤ (ℤ × ℤ) n).2
    simp

theorem isStronglyZariskiClosed_span_two_evenDiag :
    AlgHom.IsStronglyZariskiClosed (Ideal.span {(2 : ℤ)}) evenDiag ⊤ (AlgHom.id ℤ (ℤ × ℤ)) := by
  refine ⟨fun _ _ => Algebra.mem_top, fun a ha s _ => ⟨a • s, ?_, rfl⟩⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  show (2 : ℤ) ∣ ((c * 2) • s).1 - ((c * 2) • s).2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨c * (s.1 - s.2), by ring⟩

theorem not_isStronglyZariskiClosed_top_evenDiag :
    ¬ AlgHom.IsStronglyZariskiClosed (⊤ : Ideal ℤ) evenDiag ⊤ (AlgHom.id ℤ (ℤ × ℤ)) := by
  rintro ⟨-, h⟩
  obtain ⟨r, hr, e⟩ := h 1 Submodule.mem_top (1, 0) Algebra.mem_top
  rw [AlgHom.id_apply, one_smul] at e
  subst e
  have h2 : (2 : ℤ) ∣ 1 - 0 := hr
  omega

universe v u₁ u₂

theorem injective_almostStar_map_iff {V : Type u₁} [CommRing V] (m : Ideal V) (hm : m * m = m)
    {M N : ModuleCat.{u₁} V} (f : M ⟶ N) :
    Function.Injective ((ModuleCat.almostStar m).map f).hom ↔ f.hom.IsAlmostInjective m := by
  constructor
  · intro hinj a ha x hx
    let g : ModuleCat.of V m ⟶ M :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton V M x).comp m.subtype)
    have hg : ((ModuleCat.almostStar m).map f).hom g = ((ModuleCat.almostStar m).map f).hom 0 := by
      rw [map_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
      show f.hom ((b : V) • x) = 0
      rw [map_smul, LinearMap.mem_ker.1 hx, smul_zero]
    have h0 := congrArg (fun k : ModuleCat.of V m ⟶ M => k.hom ⟨a, ha⟩) (hinj hg)
    exact h0
  · intro hf
    refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
    have hgf : ∀ y, f.hom (g.hom y) = 0 := fun y =>
      congrArg (fun k : ModuleCat.of V m ⟶ N => k.hom y) hg
    have key : ∀ x (hx : x ∈ m * m), g.hom ⟨x, Ideal.mul_le_right hx⟩ = 0 := by
      intro x hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have e : (⟨a * b, Ideal.mul_le_right (Ideal.mul_mem_mul ha hb)⟩ : m) = a • ⟨b, hb⟩ := rfl
        rw [e, map_smul]
        exact hf a ha _ (LinearMap.mem_ker.2 (hgf _))
      | add x hx y hy ihx ihy =>
        have e : (⟨x + y, Ideal.mul_le_right (add_mem hx hy)⟩ : m) =
            ⟨x, Ideal.mul_le_right hx⟩ + ⟨y, Ideal.mul_le_right hy⟩ := rfl
        rw [e, map_add, ihx, ihy, add_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hx : (x : V) ∈ m * m := hm.symm ▸ x.2
    exact key x hx

theorem isGoodTriple_injective_almostStar {V : Type u₁} [CommRing V] {X : TopCat.{u₂}}
    {m : Ideal V} (hm : m * m = m) {F : TopCat.Presheaf (ModuleCat.{u₁} V) X} {Z : Closeds X}
    {U : Opens X} (h : F.IsGoodTriple m Z U) :
    Function.Injective
        ((ModuleCat.almostStar m).map (F.map (homOfLE (le_top : Z.compl ≤ ⊤)).op)).hom ∧
      Function.Injective ((ModuleCat.almostStar m).map (F.map (homOfLE h.le_compl).op)).hom :=
  ⟨(injective_almostStar_map_iff m hm _).2 h.almostInjective_compl,
    (injective_almostStar_map_iff m hm _).2 h.almostInjective_open⟩

end ZariskiClosedSanity
