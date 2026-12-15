open Lean
namespace CP467Readout
def node (tag : String) (xs : Array Json) : Json :=
  Json.arr (#[Json.str tag] ++ xs)
def encName : Name → Json
  | .anonymous => node "anonymous" #[]
  | .str p s => node "str" #[encName p, Json.str s]
  | .num p n => node "num" #[encName p, toJson n]
partial def encLevel : Level → Json
  | .zero => node "zero" #[]
  | .succ u => node "succ" #[encLevel u]
  | .max u v => node "max" #[encLevel u, encLevel v]
  | .imax u v => node "imax" #[encLevel u, encLevel v]
  | .param n => node "param" #[encName n]
  | .mvar _ => node "REJECT_LEVEL_MVAR" #[]
def encBinder : BinderInfo → Json
  | .default => Json.str "default"
  | .implicit => Json.str "implicit"
  | .strictImplicit => Json.str "strictImplicit"
  | .instImplicit => Json.str "instImplicit"
partial def encExpr : Expr → Json
  | .bvar n => node "bvar" #[toJson n]
  | .fvar _ => node "REJECT_FVAR" #[]
  | .mvar _ => node "REJECT_MVAR" #[]
  | .sort u => node "sort" #[encLevel u]
  | .const n us => node "const" #[encName n, Json.arr (us.map encLevel).toArray]
  | .app f a => node "app" #[encExpr f, encExpr a]
  | .lam n t b i => node "lam" #[encName n, encExpr t, encExpr b, encBinder i]
  | .forallE n t b i => node "forall" #[encName n, encExpr t, encExpr b, encBinder i]
  | .letE n t v b d => node "let" #[encName n, encExpr t, encExpr v, encExpr b, toJson d]
  | .lit (.natVal n) => node "nat" #[toJson n]
  | .lit (.strVal s) => node "string" #[Json.str s]
  | .mdata _ e => encExpr e
  | .proj n i e => node "proj" #[encName n, toJson i, encExpr e]
def report (name : String) (levels : List Name) (e : Expr) : Elab.Command.CommandElabM Unit := do
  let data := node "type" #[Json.arr (levels.map encName).toArray, encExpr e]
  liftIO <| IO.println ("CP467_TYPE " ++ name ++ " " ++ data.compress)
def expected (n : Name) (target : String) : Elab.Command.CommandElabM Unit := do
  match (← getEnv).find? n with
  | some (.defnInfo v) => report target v.levelParams v.value
  | _ => throwError "expected proposition definition missing"
def actual (n : Name) : Elab.Command.CommandElabM Unit := do
  match (← getEnv).find? n with
  | some (.thmInfo v) => report n.toString v.levelParams v.type
  | _ => throwError "actual theorem missing"
end CP467Readout
