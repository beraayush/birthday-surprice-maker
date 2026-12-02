# Wishprise

Birthday Surprise Maker. Frontend: `index.html`. Backend: `app.py` (Flask). Media and wish data: Cloudinary. Hosting: Vercel. No database.

## Run locally
1. Copy `.env.example` to `.env` and add your Cloudinary cloud name, API key and API secret.
2. `pip install -r requirements.txt`
3. `python app.py` then open http://localhost:5000
4. Check http://localhost:5000/api/health?store=1 (cloudinary and store should be true).

## Deploy to Vercel
1. Push this folder to GitHub and import it in Vercel (framework: Other).
2. Add CLOUDINARY_CLOUD_NAME, CLOUDINARY_API_KEY, CLOUDINARY_API_SECRET as environment variables.
3. Deploy, then open /api/health?store=1 on your Vercel URL.

In the Cloudinary console, also set a maximum upload size (Settings -> Upload).
"# birthday-surprice-maker" 
