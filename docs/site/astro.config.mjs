// @ts-check
import { defineConfig } from 'astro/config';

// GitHub Pages serves the site from a subpath; CI sets these from `actions/configure-pages`.
export default defineConfig({
	site: process.env.DOCS_SITE || undefined,
	base: process.env.DOCS_BASE || '/',
	trailingSlash: 'always',
	// GitHub Pages (Jekyll) skips folders starting with `_`, like the default `_astro`.
	build: { format: 'directory', assets: 'assets' },
});
