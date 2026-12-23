import Canon.CobordismProgram.MadsenTillmann

/-!
# The maps of Madsen–Tillmann spectra over a map of base spaces

Let `θ : X → BO(d)` be a tangential structure and let `f : Y → X` be a continuous map.  The bundle
of `θ ∘ f` is the pullback of that of `θ`.  This file has the maps that the map of bundles induces.

## Main definitions

* `Published2.MadsenTillmann.discMap θ f n`: the map of disc bundles.
* `Published2.MadsenTillmann.thomMap θ f n`: the map of Thom spaces.
* `Published2.MadsenTillmann.map θ f`: the map of Madsen–Tillmann spectra `MT(θ ∘ f) → MTθ`.
-/

open CobordismProgram CobordismProgram.MadsenTillmann

namespace Published2.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X))

/-- The **map of disc bundles** over a map `f : Y → X`, for a tangential structure `θ` on `X`.  The
discs are those of the complements of the planes in `ℝ^n`, and the disc over a point `y` of `Y` is
the disc over `f y`.  The map sends `(y, v)` to `(f y, v)`.

See more: lms-equivariant-stable p.231 -/
noncomputable def discMap (n : ℕ) : C(Disc (θ.comp f) n, Disc θ n) :=
  ⟨fun p => ⟨(f p.1.1, p.1.2), p.2⟩, by fun_prop⟩

/-- The **map of Thom spaces** over a map `f : Y → X`, for a tangential structure `θ` on `X`.  It is
the map that the map of disc bundles induces on the quotients by the sphere bundles.

See more: lms-equivariant-stable p.231 -/
noncomputable def thomMap (n : ℕ) : C(ThomSpace (θ.comp f) n, ThomSpace θ n) :=
  ⟨Quot.map (Sum.map (discMap θ f n) id) fun _ _ ⟨p, ha, hb, hp⟩ =>
    ⟨discMap θ f n p, congrArg _ ha, congrArg _ hb, hp⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((discMap θ f n).continuous.sumMap continuous_id))⟩

/-- The **map of Madsen–Tillmann spectra** `MT(θ ∘ f) → MTθ` over a map `f : Y → X`, for a
tangential structure `θ` on `X`.  It consists of the maps of Thom spaces.

See more: schommer-pries-invertible-tft p.51 -/
noncomputable def map : madsenTillmann (θ.comp f) ⟶ madsenTillmann θ where
  app := thomMap θ f
  app_base _ := rfl
  app_structMap _ _ := Quot.ind fun a => by cases a <;> rfl

end Published2.MadsenTillmann
