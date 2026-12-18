-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Choice

/-! A profile says which choices a machine never, sometimes or always shows. -/

@[expose] public section
namespace X86

/-- How often a machine shows a choice where it could. -/
inductive Policy | never | may | always

def Policy.admits : Policy → (shown : Bool) → Bool
  | .never, shown => !shown
  | .may, _ => true
  | .always, shown => shown

/-- The `wish`, if the policy admits it, and otherwise its opposite. -/
def Policy.pick (x : Policy) (wish : Bool) : Bool := if x.admits wish then wish else !wish

/-- When a machine shows each choice. Rules that ask `allows` treat `always` as `may`. -/
abbrev Profile := Choice → Policy

namespace Profile

abbrev allows (p : Profile) (d : Choice) : Bool := (p d).admits true

/-- No `Choice` is shown, but as `AccessLog.trapFirst` says. Chips always show a few, so this is no
real processor. -/
def strict : Profile := fun _ => .never

/-- Every `Choice` may show. Most `Quirk`s follow each processor's vendor, so this is not the union
of the two vendors' machines. -/
def all : Profile := fun _ => .may

-- NOTE (Noble offline differential oracle shim):
-- Narrowing combinators (`with*` profile relaxations) are intentionally omitted
-- from this non-TCB oracle so only manual-only profiles are representable.

def Le (p q : Profile) : Prop := ∀ d shown, (p d).admits shown → (q d).admits shown

end Profile
end X86
