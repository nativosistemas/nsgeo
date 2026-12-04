# nsgeo
Proyecto de aprendizaje en Lean 4 para formalizar la geometría axiomática de Euclides y Hilbert, desarrollado en colaboración con otro agente.

## Estructura

```
NSGeo.lean              -- punto de entrada: importa todos los módulos
NSGeo/Incidencia.lean   -- grupo I de Hilbert: axiomas de incidencia (plano)
lakefile.toml           -- configuración del proyecto (Lake)
lean-toolchain          -- versión de Lean
```

## Compilar

Requiere [elan](https://github.com/leanprover/elan) (instala Lean automáticamente).

```bash
lake build
```

La CI de GitHub Actions compila el proyecto en cada push.
